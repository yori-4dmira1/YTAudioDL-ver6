#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
app.py — YouTube Audio Downloader

yt-dlp を子プロセスとして呼び出し、進捗を標準出力から読み取る。
依存バイナリは runtime.py が自動で用意するため、利用者の準備は不要。

権利上ダウンロードが許されている動画にのみ使用してください。
"""

from __future__ import annotations

import json
import os
import queue
import re
import subprocess
import sys
import tempfile
import threading
import tkinter as tk
from pathlib import Path
from tkinter import filedialog, messagebox, ttk
from urllib.parse import parse_qs, urlencode, urlparse, urlunparse

import runtime

AUDIO_FORMAT = "m4a"  # 固定。Windows標準環境で追加コーデック無しに再生・サムネ表示できる形式。

# --- 音質 ---
# YouTube の音声は、AAC(m4a)が約128kbps、opus が約130〜160kbps 程度が上限。
# 出力が m4a で元も AAC の場合、yt-dlp(ffmpeg)は再エンコードせずコピーするだけなので
# ビットレートの指定は無視される。数値を選んだときに確実に反映させるため、
# その場合は opus を元にして AAC へ再エンコードする。
BITRATE_ORIG = "元のまま（高速）"
BITRATE_CHOICES = [BITRATE_ORIG, "128", "192", "256", "320"]
# 元のまま: AAC(m4a)をそのままコピーする(再エンコード無し・速い)。
FORMAT_SELECTOR_COPY = "bestaudio[ext=m4a]/bestaudio/best"
# 数値指定: opus を優先して取得し、指定ビットレートの AAC へ変換する。
FORMAT_SELECTOR_REENCODE = "bestaudio[acodec^=opus]/bestaudio/best"
# カバー画像用に動画の1コマを取り出すときの映像フォーマット
VIDEO_FORMAT_SELECTOR = "bestvideo[height<=1080]/bestvideo/best"
CONCURRENT_FRAGMENTS = "4"

# --- カバー画像の形 ---
# 16:9 の画像をそのまま埋め込むと、スマホの再生画面(正方形表示)で中央が拡大されて
# 引き伸ばされ、荒く見える。事前に正方形へ整えておくことで防ぐ。
#   pad : 画像全体を元の解像度のまま中央に置き、上下を黒帯で埋めて正方形にする
#   crop: 中央を正方形に切り抜く(左右が欠ける。解像度は元の高さまで下がる)
COVER_FILTERS = {
    "pad": "pad='max(iw,ih)':'max(iw,ih)':'(ow-iw)/2':'(oh-ih)/2':black",
    "crop": "crop='min(iw,ih)':'min(iw,ih)'",
    "none": None,
}
COVER_SHAPE_LABELS = {
    "pad": "正方形・全体表示（黒帯あり）",
    "crop": "正方形・中央を切り抜き",
    "none": "加工しない（元の16:9）",
}
COVER_SOURCE_LABELS = {
    "thumbnail": "元のサムネイル",
    "frame": "切り出し開始位置の映像",
}


# ニコニコ動画など、ログインが必要な動画向け。ブラウザのCookieを yt-dlp に読み込ませる。
COOKIE_LABELS = {
    "none": "使用しない",
    "firefox": "Firefox",
    "chrome": "Chrome",
    "edge": "Edge",
}


def _key_from_label(mapping: dict, label: str, default: str) -> str:
    for k, v in mapping.items():
        if v == label:
            return k
    return default

# yt-dlp に機械可読な進捗を吐かせるためのテンプレート
PROGRESS_TEMPLATE = (
    "PROG|%(progress._percent_str)s|%(progress._speed_str)s|"
    "%(progress._eta_str)s|%(info.title)s"
)
PROG_RE = re.compile(r"^PROG\|")
ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")


def _parse_time(text: str) -> float | None:
    """'90' / '1:30' / '01:02:03' / '1:30.5' を秒数に変換する。空欄は None。

    形式が不正な場合は ValueError を送出する。
    """
    t = text.strip().replace("：", ":")  # 全角コロンも受け付ける
    if not t:
        return None
    parts = t.split(":")
    if len(parts) > 3:
        raise ValueError(text)
    try:
        nums = [float(p) for p in parts]
    except ValueError:
        raise ValueError(text)
    if any(n < 0 for n in nums):
        raise ValueError(text)
    sec = 0.0
    for n in nums:
        sec = sec * 60 + n
    return sec


def _fmt_seconds(sec: float) -> str:
    """yt-dlp に渡す秒数表記(指数表記を避ける)。"""
    return format(sec, "f").rstrip("0").rstrip(".") or "0"


def _time_label(sec: float) -> str:
    """ファイル名に付ける時間ラベル(例: 1m30s / 1h02m03s)。コロンは使えないため。"""
    total = int(sec)
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    return f"{h}h{m:02d}m{s:02d}s" if h else f"{m}m{s:02d}s"


def _tk_safe(text: str) -> str:
    """Tk が表示できない BMP 外の文字(一部の絵文字など)を '?' に置き換える。

    環境によっては BMP 外の文字を Label に渡すと例外や文字化けの原因になる。
    """
    return "".join(ch if ord(ch) <= 0xFFFF else "?" for ch in text)


def _has_explicit_video_id(url: str) -> bool:
    """URLが特定の1本の動画を指しているか(=動画IDを含むか)を判定する。

    True の場合は単体動画として list/index を取り除ける。
    False の場合(例: youtube.com/playlist?list=...)は動画IDが無いため、
    単体動画に変換しようがなく、再生リストとして扱うしかない。
    """
    try:
        p = urlparse(url)
    except Exception:
        return True  # 解析できない場合は安全側(単体動画扱い)にしておく
    host = p.netloc.lower()
    if host.startswith("www."):
        host = host[4:]
    path = p.path

    if host == "youtu.be":
        return bool(path.strip("/"))
    if "youtube.com" in host:
        if path.startswith(("/shorts/", "/embed/", "/live/", "/v/")):
            return True
        if path == "/watch":
            qs = parse_qs(p.query)
            return bool(qs.get("v", [""])[0])
        return False  # /playlist など動画IDを含まないパス
    return True  # YouTube以外のURLはそのまま単体として扱う


def _strip_playlist_params(url: str) -> str:
    """list= / index= / start_radio= を取り除き、動画1本だけを指すURLにする。

    これにより、再生リストの途中で開いた動画や「ミックスリスト」内の動画でも、
    yt-dlp が再生リスト/ミックスの展開処理に入らず常に単体動画として扱える。
    """
    try:
        p = urlparse(url)
        qs = parse_qs(p.query)
        for key in ("list", "index", "start_radio", "pp"):
            qs.pop(key, None)
        new_query = urlencode({k: v[0] for k, v in qs.items()})
        return urlunparse(p._replace(query=new_query))
    except Exception:
        return url


def _url_host(url: str) -> str:
    try:
        host = urlparse(url).netloc.lower()
    except Exception:
        return ""
    return host[4:] if host.startswith("www.") else host


def _is_youtube(url: str) -> bool:
    h = _url_host(url)
    return h == "youtu.be" or h == "youtube.com" or h.endswith(".youtube.com") \
        or h.endswith("youtube-nocookie.com")


def _is_niconico(url: str) -> bool:
    h = _url_host(url)
    return h == "nico.ms" or h == "nicovideo.jp" or h.endswith(".nicovideo.jp")


# ニコニコ動画の「複数の動画をまとめて指す」URLのパス。
#   マイリスト / シリーズ / ユーザーの投稿動画 / タグ / 検索
_NICO_PLAYLIST_RE = re.compile(
    r"^/(?:user/\d+(?:/(?:video|mylist|series)\b.*)?/?$"
    r"|(?:user/\d+/)?(?:my/)?mylist/"
    r"|(?:user/\d+/)?series/"
    r"|tag/|search/)"
)
_NICO_ID_RE = re.compile(r"^/((?:[a-z]{2})?\d+)/?$")


def _normalize_niconico(url: str) -> str:
    """短縮URL(nico.ms/sm9 など)を通常のURLに揃える。"""
    if _url_host(url) != "nico.ms":
        return url
    p = urlparse(url)
    m = _NICO_ID_RE.match(p.path)
    path = f"/watch/{m.group(1)}" if m else p.path
    return urlunparse(("https", "www.nicovideo.jp", path, "", "", ""))


def _classify_url(url: str, playlist_mode: bool) -> tuple[str, bool]:
    """URLごとに、yt-dlp に渡すURLと「再生リストとして扱うか」を決める。

    YouTube:
      - 動画IDを含まない再生リストURLは、常に再生リストとして扱う。
      - 動画IDに &list=... が付いている場合は、「再生リストとして扱う」がオンのときだけ
        リストとして扱い、オフなら list 等を取り除いて動画1本だけにする。
    ニコニコ動画:
      - マイリスト・シリーズ・ユーザーの投稿動画・タグ・検索は再生リストとして扱う。
      - watch ページは常に動画1本。
    その他のサイト:
      - 「再生リストとして扱う」のチェックに従う。
    """
    if _is_youtube(url):
        if not _has_explicit_video_id(url):
            return url, True
        try:
            has_list = "list" in parse_qs(urlparse(url).query)
        except Exception:
            has_list = False
        if playlist_mode and has_list:
            return url, True
        return _strip_playlist_params(url), False
    if _is_niconico(url):
        url = _normalize_niconico(url)
        return url, bool(_NICO_PLAYLIST_RE.match(urlparse(url).path))
    return url, playlist_mode


def _source_is_aac(acodec: str | None, url: str) -> bool:
    """元の音声が AAC 系か。AAC を m4a にするときは再エンコードされず、コピーされる。"""
    a = (acodec or "").lower()
    if a.startswith(("mp4a", "aac")):
        return True
    if a in ("", "none", "unknown"):
        return not _is_youtube(url)  # 不明な場合、YouTube以外はAAC配信が大半
    return False


# ==========================================================================
# 初回セットアップ画面
# ==========================================================================
class SetupWindow(tk.Toplevel):
    def __init__(self, master):
        super().__init__(master)
        self.title("初期設定")
        self.geometry("420x150")
        self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", lambda: None)
        self.ok = False
        self.q: queue.Queue = queue.Queue()

        ttk.Label(self, text="必要なコンポーネントを準備しています").pack(pady=(20, 4))
        self.msg = ttk.Label(self, text="接続しています…", foreground="#555")
        self.msg.pack()
        self.bar = ttk.Progressbar(self, mode="indeterminate", length=340)
        self.bar.pack(pady=16)
        self.bar.start(12)

        self.transient(master)
        self.grab_set()
        threading.Thread(target=self._work, daemon=True).start()
        self.after(100, self._poll)

    def _work(self):
        try:
            runtime.ensure_all(
                on_status=lambda m: self.q.put(("status", m)),
                on_progress=lambda label, pct: self.q.put(("prog", label, pct)),
            )
            self.q.put(("done", None))
        except Exception as e:
            self.q.put(("fail", e))

    def _poll(self):
        try:
            while True:
                kind, *rest = self.q.get_nowait()
                if kind == "status":
                    self.msg["text"] = rest[0]
                elif kind == "prog":
                    label, pct = rest
                    if pct >= 0:
                        if self.bar["mode"] != "determinate":
                            self.bar.stop()
                            self.bar.configure(mode="determinate", maximum=100)
                        self.bar["value"] = pct
                        self.msg["text"] = f"{label}  {pct:.0f}%"
                elif kind == "done":
                    self.ok = True
                    self.destroy()
                    return
                elif kind == "fail":
                    self.bar.stop()
                    messagebox.showerror(
                        "セットアップ失敗",
                        "必要なファイルを取得できませんでした。\n"
                        "ネットワーク接続やセキュリティソフトの設定をご確認ください。\n\n"
                        f"詳細: {rest[0]}",
                        parent=self,
                    )
                    self.destroy()
                    return
        except queue.Empty:
            pass
        self.after(100, self._poll)


# ==========================================================================
# メインウィンドウ
# ==========================================================================
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("YouTube Audio Downloader")
        self.geometry("700x780")
        self.resizable(False, False)

        self.q: queue.Queue = queue.Queue()
        self.batch_queue: queue.Queue = queue.Queue()
        self.worker_running = False
        self.proc: subprocess.Popen | None = None
        self.cancelled = False
        self.cfg = runtime.load_config()
        self._run_token = 0

        self._build_ui()
        self.after(100, self._poll)
        self.after(200, self._setup)
        self.protocol("WM_DELETE_WINDOW", self._on_close)

    # ---------- セットアップ ----------
    def _setup(self):
        if runtime.is_ready():
            threading.Thread(target=self._bg_update, daemon=True).start()
            return
        self.withdraw()
        win = SetupWindow(self)
        self.wait_window(win)
        if not win.ok:
            self.destroy()
            return
        self.deiconify()

    def _bg_update(self):
        msg = runtime.update_ytdlp()
        self.q.put(("status", f"準備完了（{msg}）"))

    # ---------- UI ----------
    def _build_ui(self):
        frm = ttk.Frame(self)
        frm.pack(fill="both", expand=True, padx=14, pady=12)

        ttk.Label(frm, text="URL（YouTube・ニコニコ動画など。再生リストも可、1行に1つ）").grid(
            row=0, column=0, columnspan=4, sticky="w"
        )
        self.urls = tk.Text(frm, height=6, width=72)
        self.urls.grid(row=1, column=0, columnspan=4, sticky="we", pady=(2, 10))

        ttk.Label(frm, text="保存先").grid(row=2, column=0, sticky="w")
        self.out_var = tk.StringVar(value=self.cfg["output_dir"])
        ttk.Entry(frm, textvariable=self.out_var).grid(
            row=2, column=1, columnspan=2, sticky="we", padx=4
        )
        ttk.Button(frm, text="参照…", width=8, command=self._choose_dir).grid(
            row=2, column=3, sticky="e"
        )

        ttk.Label(frm, text="音質(kbps)").grid(row=3, column=0, sticky="w", pady=(10, 0))
        saved_br = str(self.cfg["bitrate"])
        if saved_br == "orig":
            br_init = BITRATE_ORIG
        elif saved_br in BITRATE_CHOICES:
            br_init = saved_br
        else:
            br_init = "192"
        self.br = tk.StringVar(value=br_init)
        self.br_box = ttk.Combobox(frm, textvariable=self.br, values=BITRATE_CHOICES,
                                   state="readonly", width=14)
        self.br_box.grid(row=3, column=1, sticky="w", pady=(10, 0))
        ttk.Label(frm, text="出力形式: m4a 固定", foreground="#666").grid(
            row=3, column=2, columnspan=2, sticky="e", pady=(10, 0)
        )

        self.meta = tk.BooleanVar(value=self.cfg["embed_metadata"])
        ttk.Checkbutton(
            frm, text="サムネイル画像・曲情報をファイルに埋め込む", variable=self.meta
        ).grid(row=4, column=0, columnspan=2, sticky="w", pady=(10, 0))

        self.playlist_mode = tk.BooleanVar(value=False)
        ttk.Checkbutton(
            frm,
            text="再生リストのURLとして扱う（全曲まとめてダウンロード）",
            variable=self.playlist_mode,
        ).grid(row=4, column=2, columnspan=1, sticky="e", pady=(10, 0))

        # --- カバー画像の形 ---
        cover_frm = ttk.Frame(frm)
        cover_frm.grid(row=5, column=0, columnspan=4, sticky="w", pady=(8, 0))
        ttk.Label(cover_frm, text="カバー画像の形:").pack(side="left")
        shape_key = self.cfg.get("cover_shape", "pad")
        self.cover_shape = tk.StringVar(
            value=COVER_SHAPE_LABELS.get(shape_key, COVER_SHAPE_LABELS["pad"])
        )
        ttk.Combobox(
            cover_frm, textvariable=self.cover_shape,
            values=list(COVER_SHAPE_LABELS.values()), state="readonly", width=26,
        ).pack(side="left", padx=(6, 0))
        ttk.Label(cover_frm, text="（スマホで拡大・荒れを防ぐ）",
                  foreground="#777", font=("", 8)).pack(side="left", padx=(8, 0))

        # --- ログイン情報(ブラウザのCookie) ---
        cookie_frm = ttk.Frame(frm)
        cookie_frm.grid(row=6, column=0, columnspan=4, sticky="w", pady=(6, 0))
        ttk.Label(cookie_frm, text="ログイン情報:").pack(side="left")
        cookie_key = self.cfg.get("cookies_browser", "none")
        self.cookie_browser = tk.StringVar(
            value=COOKIE_LABELS.get(cookie_key, COOKIE_LABELS["none"])
        )
        ttk.Combobox(
            cookie_frm, textvariable=self.cookie_browser,
            values=list(COOKIE_LABELS.values()), state="readonly", width=12,
        ).pack(side="left", padx=(6, 0))
        ttk.Label(cookie_frm, text="（ログインが必要な動画向け。そのブラウザでログイン済みであること）",
                  foreground="#777", font=("", 8)).pack(side="left", padx=(8, 0))

        # --- 再生リストの範囲指定 (n曲目 ～ m曲目) ---
        range_frm = ttk.Frame(frm)
        range_frm.grid(row=7, column=0, columnspan=4, sticky="w", pady=(8, 0))
        ttk.Label(range_frm, text="再生リストの範囲:").pack(side="left")
        self.pl_start = tk.StringVar(value="")
        self.pl_end = tk.StringVar(value="")
        vcmd = (self.register(lambda s: s == "" or (s.isascii() and s.isdigit())), "%P")
        ttk.Entry(range_frm, textvariable=self.pl_start, width=5,
                  validate="key", validatecommand=vcmd).pack(side="left", padx=(6, 2))
        ttk.Label(range_frm, text="曲目 ～").pack(side="left")
        ttk.Entry(range_frm, textvariable=self.pl_end, width=5,
                  validate="key", validatecommand=vcmd).pack(side="left", padx=(6, 2))
        ttk.Label(range_frm, text="曲目").pack(side="left")
        ttk.Label(range_frm, text="（空欄＝最初／最後まで）",
                  foreground="#777", font=("", 8)).pack(side="left", padx=(8, 0))

        # --- 時間の切り出し (開始 ～ 終了) ---
        time_frm = ttk.Frame(frm)
        time_frm.grid(row=8, column=0, columnspan=4, sticky="w", pady=(8, 0))
        ttk.Label(time_frm, text="切り出し(任意):").pack(side="left")
        self.sec_start = tk.StringVar(value="")
        self.sec_end = tk.StringVar(value="")
        ttk.Entry(time_frm, textvariable=self.sec_start, width=9).pack(side="left", padx=(6, 2))
        ttk.Label(time_frm, text="～").pack(side="left")
        ttk.Entry(time_frm, textvariable=self.sec_end, width=9).pack(side="left", padx=(6, 2))
        ttk.Label(time_frm, text="例: 1:30 / 0:02:15 / 90（秒）　空欄＝最初／最後まで",
                  foreground="#777", font=("", 8)).pack(side="left", padx=(8, 0))

        # --- 切り出し時に埋め込む画像 ---
        src_frm = ttk.Frame(frm)
        src_frm.grid(row=9, column=0, columnspan=4, sticky="w", pady=(6, 0))
        ttk.Label(src_frm, text="切り出し時のカバー画像:").pack(side="left")
        source_key = self.cfg.get("cover_source", "thumbnail")
        self.cover_source = tk.StringVar(
            value=COVER_SOURCE_LABELS.get(source_key, COVER_SOURCE_LABELS["thumbnail"])
        )
        ttk.Combobox(
            src_frm, textvariable=self.cover_source,
            values=list(COVER_SOURCE_LABELS.values()), state="readonly", width=22,
        ).pack(side="left", padx=(6, 0))
        ttk.Label(src_frm, text="（切り出しを指定したときだけ有効）",
                  foreground="#777", font=("", 8)).pack(side="left", padx=(8, 0))

        ttk.Label(
            frm,
            text=(
                "※音質: YouTubeの音源は最大でも約128〜160kbpsです。数値を選ぶとその値で再エンコードしますが、\n"
                "　元以上の音質にはなりません。「元のまま」は再エンコードなしで高速です。\n"
                "※オフでも、動画IDを含まない再生リストURLは自動的に全曲取得します。動画1本のURLに\n"
                "　&list=... が付いている場合は、その1本だけを取得します。\n"
                "※範囲指定は再生リスト取得時のみ有効です。ミックスリストは内容が変わることがあるため範囲で絞れます。\n"
                "※切り出しは今回追加するすべてのURL（再生リストなら各曲）に同じ時間を適用し、ファイル名に\n"
                "　[開始-終了] が付きます。範囲・切り出し欄は追加後に自動で空になります。\n"
                "※「開始位置の映像」は曲ごとに映像を取得するため、その分だけ時間がかかります。\n"
                "※ニコニコ動画は、動画・マイリスト・シリーズ・ユーザーの投稿動画のURLに対応しています。\n"
                "　ログインが必要な動画は、ログイン済みのブラウザを「ログイン情報」で選んでください\n"
                "　（Chrome/Edgeは環境によって読み込めないことがあり、その場合はFirefoxが確実です）。"
            ),
            foreground="#777", font=("", 8), wraplength=620, justify="left",
        ).grid(row=10, column=0, columnspan=4, sticky="w", pady=(6, 0))

        self.bar = ttk.Progressbar(frm, maximum=100)
        self.bar.grid(row=11, column=0, columnspan=4, sticky="we", pady=(14, 4))

        self.status = ttk.Label(frm, text="起動中…", anchor="w", foreground="#444")
        self.status.grid(row=12, column=0, columnspan=4, sticky="we")

        bar = ttk.Frame(frm)
        bar.grid(row=13, column=0, columnspan=4, sticky="we", pady=(12, 0))
        ttk.Button(bar, text="コンポーネント再取得", command=self._repair).pack(side="left")
        self.cancel_btn = ttk.Button(bar, text="中止", command=self._cancel,
                                     state="disabled")
        self.cancel_btn.pack(side="right", padx=(6, 0))
        self.dl_btn = ttk.Button(bar, text="ダウンロード", command=self._start)
        self.dl_btn.pack(side="right")

        frm.columnconfigure(1, weight=1)

    def _choose_dir(self):
        d = filedialog.askdirectory(initialdir=self.out_var.get())
        if d:
            self.out_var.set(d)

    def _repair(self):
        if not messagebox.askyesno(
            "再取得", "yt-dlp と ffmpeg を削除して取得し直します。よろしいですか？"
        ):
            return
        runtime.reset()
        win = SetupWindow(self)
        self.wait_window(win)

    # ---------- URL の前処理 ----------
    def _prepare_urls(self, raw_urls: list[str]) -> list[tuple[list[str], bool]]:
        """URLを種類ごとに分け、(URL一覧, 再生リストとして扱うか) のグループにする。

        1つの yt-dlp 実行には「再生リストとして扱う/扱わない」のどちらか一方しか
        指定できないため、単体動画と再生リストは別々の実行に分ける。
        """
        singles: list[str] = []
        playlists: list[str] = []
        for u in raw_urls:
            new_url, is_playlist = _classify_url(u, bool(self.playlist_mode.get()))
            (playlists if is_playlist else singles).append(new_url)
        groups: list[tuple[list[str], bool]] = []
        if singles:
            groups.append((singles, False))
        if playlists:
            groups.append((playlists, True))
        return groups

    # ---------- 実行 ----------
    def _args(self, batch: dict) -> list[str]:
        out = Path(self.out_var.get())
        as_playlist = batch["as_playlist"]
        playlist_flag = "--yes-playlist" if as_playlist else "--no-playlist"
        # 再生リスト取得時のみ連番を付け、単体動画取得時はタイトルのみにする。
        # (playlist_index|)s: 存在すれば実際の番号、無ければ空文字
        # (playlist_index&. |)s: 存在すれば区切りの ". " のみ、無ければ空文字
        # 時間を切り出す場合は、全編を保存したファイルと名前が衝突して
        # 「ダウンロード済み」としてスキップされないよう、範囲をファイル名に付ける。
        outtmpl = (
            "%(playlist_index|)s%(playlist_index&. |)s%(title)s"
            + batch["suffix"] + ".%(ext)s"
        )
        keep_original = batch["bitrate"] == "orig"
        args = [
            str(runtime.YTDLP),
            # 標準出力の文字コードをUTF-8に固定する(日本語タイトルの文字化け対策)。
            "--encoding", "utf-8",
            "--ffmpeg-location", str(runtime.BIN_DIR),
            "--paths", str(out),
            "-o", outtmpl,
            "-f", FORMAT_SELECTOR_COPY if keep_original else FORMAT_SELECTOR_REENCODE,
            "-x", "--audio-format", AUDIO_FORMAT,
            "--concurrent-fragments", CONCURRENT_FRAGMENTS,
            playlist_flag,
            "--newline", "--no-colors", "--no-warnings",
            "--progress-template", PROGRESS_TEMPLATE,
            "--ignore-errors",
        ]
        if not keep_original:
            # 単位(K)を付けない数値で渡す。数値だけなら yt-dlp はキロビット毎秒として扱う。
            args += ["--audio-quality", batch["bitrate"]]
        # 再生リストの範囲指定 (例: 5曲目～10曲目 → "5:10"、5曲目以降 → "5:"、先頭～10曲目 → "1:10")
        if as_playlist and (batch["pl_start"] or batch["pl_end"]):
            start = batch["pl_start"] or "1"
            end = batch["pl_end"] or ""
            args += ["--playlist-items", f"{start}:{end}"]
        # 時間の切り出し (例: "*90-165"、終了を省略すると "*90-inf")
        if batch["sec_start"] is not None or batch["sec_end"] is not None:
            s = _fmt_seconds(batch["sec_start"] or 0.0)
            e = "inf" if batch["sec_end"] is None else _fmt_seconds(batch["sec_end"])
            args += ["--download-sections", f"*{s}-{e}"]
        if batch["embed_meta"]:
            args += ["--embed-thumbnail", "--embed-metadata"]
            flt = COVER_FILTERS.get(batch["cover_shape"])
            if flt:
                # サムネイルを正方形に加工する。yt-dlp は元がjpgだと変換を省くため、
                # 確実に加工が走るよう png へ変換する(PNGは埋め込みにも対応)。
                # --ppa の値は shlex で分割されるため、フィルタ式は二重引用符で囲む。
                args += [
                    "--convert-thumbnails", "png",
                    "--ppa", f'ThumbnailsConvertor+ffmpeg_o:-vf "{flt}"',
                ]
        if batch["need_paths"]:
            # 完成した音声ファイルのパス・動画URL・元の音声コーデックを受け取る(後処理用)。
            # --print は静音・シミュレートを暗黙に有効にするため、打ち消しておく。
            args += [
                "--print", "after_move:FILEINFO %(.{filepath,webpage_url,acodec})j",
                "--no-simulate", "--no-quiet", "--progress",
            ]
        args += self._cookie_args(batch)
        return args + batch["urls"]

    def _start(self):
        if not runtime.is_ready():
            messagebox.showwarning("未準備", "コンポーネントの取得が完了していません。")
            return
        raw_urls = [u.strip() for u in self.urls.get("1.0", "end").splitlines() if u.strip()]
        if not raw_urls:
            messagebox.showinfo("URLなし", "URLを入力してください。")
            return
        # --- 再生リストの範囲の検証 ---
        pl_start = self.pl_start.get().strip()
        pl_end = self.pl_end.get().strip()
        if pl_start == "0" or pl_end == "0":
            messagebox.showerror("範囲の指定", "曲の番号は 1 以上で指定してください。")
            return
        if pl_start and pl_end and int(pl_start) > int(pl_end):
            messagebox.showerror(
                "範囲の指定", "開始の曲番号が終了より大きくなっています。"
            )
            return

        # --- 時間の切り出しの検証 ---
        try:
            sec_start = _parse_time(self.sec_start.get())
            sec_end = _parse_time(self.sec_end.get())
        except ValueError:
            messagebox.showerror(
                "時間の形式",
                "時間は「90」「1:30」「0:02:15」のような形式で入力してください。",
            )
            return
        if sec_start is not None and sec_end is not None and sec_start >= sec_end:
            messagebox.showerror("時間の指定", "開始は終了より前の時刻にしてください。")
            return

        os.makedirs(self.out_var.get(), exist_ok=True)
        self._save_settings()

        groups = self._prepare_urls(raw_urls)

        suffix = ""
        if sec_start is not None or sec_end is not None:
            s_label = _time_label(sec_start or 0.0)
            e_label = "end" if sec_end is None else _time_label(sec_end)
            suffix = f" [{s_label}-{e_label}]"

        # 画面の設定は、後から変えても待機中の項目に影響しないよう投入時点の値を保持する。
        cover_shape = _key_from_label(COVER_SHAPE_LABELS, self.cover_shape.get(), "pad")
        cover_source = _key_from_label(COVER_SOURCE_LABELS, self.cover_source.get(), "thumbnail")
        has_time = sec_start is not None or sec_end is not None

        cookies = _key_from_label(COOKIE_LABELS, self.cookie_browser.get(), "none")
        numeric = self._bitrate_value() != "orig"

        common = {
            "pl_start": pl_start,
            "pl_end": pl_end,
            "sec_start": sec_start,
            "sec_end": sec_end,
            "suffix": suffix,
            "bitrate": self._bitrate_value(),
            "embed_meta": bool(self.meta.get()),
            "cover_shape": cover_shape,
            # 開始位置の映像を使えるのは、切り出し指定があり、カバー埋め込みが有効なときだけ。
            "use_frame": (cover_source == "frame" and has_time and bool(self.meta.get())),
            "cookies": cookies,
        }

        # ダウンロード中でも次々に追加できるよう、キューに積むだけにする。
        # 実際の処理はワーカースレッドが順番に取り出して行う。
        for urls, as_playlist in groups:
            batch = dict(common)
            batch["urls"] = urls
            batch["as_playlist"] = as_playlist
            # 完成したファイルのパスが必要になる場合(後処理で使う):
            #  - 時間を切り出したとき(ファイルの長さ情報を実データに合わせ直す)
            #  - 数値の音質を選び、YouTube以外のURLを含むとき
            #    (元がAAC(ニコニコ動画など)だと、そのままコピーされて音質指定が効かないため)
            batch["need_paths"] = has_time or (
                numeric and any(not _is_youtube(u) for u in urls)
            )
            self.batch_queue.put(batch)
        self.urls.delete("1.0", "end")  # 投入済みなのですぐに欄をクリアする
        # 範囲・切り出しは「今回のURLだけ」に効かせたいので、次の入力に
        # 意図せず引き継がれて全編ダウンロードのつもりが切り出しになる事故を防ぐ。
        for var in (self.pl_start, self.pl_end, self.sec_start, self.sec_end):
            var.set("")
        self.cancel_btn["state"] = "normal"

        if self.worker_running:
            self.status["text"] = f"キューに追加しました（待機中の項目あり）"
        else:
            self.worker_running = True
            self.cancelled = False
            threading.Thread(target=self._worker_loop, daemon=True).start()

    def _worker_loop(self):
        """キューにある限り、順番にダウンロードを実行し続ける。"""
        while True:
            try:
                batch = self.batch_queue.get_nowait()
            except queue.Empty:
                break
            if self.cancelled:
                # 中止後に残っていたキューは処理せず破棄する。
                continue
            self._run_token += 1
            self.q.put(("batch_start", batch["as_playlist"]))
            self._run_one(batch)
        self.worker_running = False
        self.q.put(("queue_empty", None))

    def _bitrate_value(self) -> str:
        """コンボボックスの表示値を内部値に変換する('orig' または '128' 等)。"""
        v = self.br.get()
        return "orig" if v == BITRATE_ORIG else v

    def _save_settings(self):
        self.cfg.update({
            "output_dir": self.out_var.get(),
            "bitrate": self._bitrate_value(),
            "embed_metadata": bool(self.meta.get()),
            "cover_shape": _key_from_label(COVER_SHAPE_LABELS, self.cover_shape.get(), "pad"),
            "cover_source": _key_from_label(COVER_SOURCE_LABELS, self.cover_source.get(), "thumbnail"),
            "cookies_browser": _key_from_label(COOKIE_LABELS, self.cookie_browser.get(), "none"),
        })
        runtime.save_config(self.cfg)

    def _on_close(self):
        self._save_settings()
        if self.proc:
            runtime.kill_process_tree(self.proc)
        self.destroy()

    def _popen(self, args: list[str]) -> subprocess.Popen:
        """子プロセスを起動する(中止ボタンで止められるよう self.proc に保持する)。"""
        # 日本語Windowsでは、パイプ経由の子プロセスの標準出力が既定で
        # cp932 になり、こちらがUTF-8として読むと文字化けする。
        # 環境変数でも UTF-8 を強制する(--encoding との二重の対策)。
        env = os.environ.copy()
        env["PYTHONUTF8"] = "1"
        env["PYTHONIOENCODING"] = "utf-8"
        p = subprocess.Popen(
            args,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
            bufsize=1, env=env, **runtime.no_window_kwargs(),
            **runtime.process_group_kwargs(),
        )
        self.proc = p
        return p

    def _run_one(self, batch: dict):
        done_files: list[dict] = []
        try:
            p = self._popen(self._args(batch))
            for line in p.stdout:
                self._handle_line(ANSI_RE.sub("", line.strip()), done_files)
            code = p.wait()

            fix_failed = 0
            frame_failed = 0
            if done_files and not self.cancelled:
                # 先に長さ情報・音質を整え、そのあとでカバー画像を差し替える。
                fix_failed = self._finalize_files(done_files, batch)
                if batch["use_frame"] and not self.cancelled:
                    frame_failed = self._make_frame_covers(done_files, batch)

            if self.cancelled:
                self.q.put(("item_done", "中止しました", False))
            elif code == 0:
                msg = "完了しました"
                if fix_failed:
                    msg += f"（{fix_failed}件は長さ・音質の補正に失敗しました）"
                if frame_failed:
                    msg += f"（{frame_failed}件は映像を取得できず、元のサムネイルのままです）"
                self.q.put(("item_done", msg, True))
            else:
                self.q.put(("item_done", f"一部または全部が失敗しました（コード {code}）", False))
        except Exception as e:
            self.q.put(("item_done", f"エラー: {e}", False))
        finally:
            self.proc = None

    def _cookie_args(self, batch: dict) -> list[str]:
        key = batch.get("cookies", "none")
        return ["--cookies-from-browser", key] if key and key != "none" else []

    # ---------- 完成したファイルの後処理 ----------
    def _finalize_files(self, done_files: list[dict], batch: dict) -> int:
        """完成した各ファイルを ffmpeg で作り直す。失敗した件数を返す。

        1) 時間を切り出したファイルは、中身は切り出した部分だけなのに、ヘッダ(長さ・
           編集リスト)に元動画の長さが残ることがある。プレーヤーはヘッダを見るため、
           長さが元動画のままに表示され、ビットレート(=サイズ÷長さ)も異常な値になる。
           コピーし直して、ヘッダを実データから作り直す。音声は無劣化のまま。
        2) 数値の音質を選んだのに元がAACだった場合(ニコニコ動画など)は、yt-dlp が
           再エンコードせずコピーするだけで指定が反映されない。ここで指定の
           ビットレートへ再エンコードする。
        """
        numeric = batch["bitrate"] != "orig"
        has_time = batch["sec_start"] is not None or batch["sec_end"] is not None
        failed = 0
        total = len(done_files)
        for i, job in enumerate(done_files, 1):
            if self.cancelled:
                break
            url = job.get("webpage_url") or ""
            kbps = None
            if numeric and _source_is_aac(job.get("acodec"), url):
                kbps = batch["bitrate"]
            if not has_time and kbps is None:
                continue
            self.q.put(("status", f"ファイルを整えています…（{i}/{total}）"))
            try:
                ok = self._finalize_audio(Path(job["filepath"]), kbps)
            except Exception:
                ok = False
            if not ok and not self.cancelled:
                failed += 1
        return failed

    def _finalize_audio(self, path: Path, reencode_kbps: str | None) -> bool:
        """m4a を作り直して置き換える。カバー画像・曲情報(タグ)は引き継ぐ。"""
        if not path.is_file():
            return False
        out_tmp = path.with_name(path.stem + ".fixtmp.m4a")
        cmd = [str(runtime.FFMPEG), "-v", "error", "-y", "-i", str(path), "-map", "0"]
        if reencode_kbps:
            cmd += ["-c:v", "copy", "-c:a", "aac", "-b:a", f"{reencode_kbps}k"]
        else:
            cmd += ["-c", "copy"]
        cmd += ["-map_metadata", "0", "-movflags", "+faststart", str(out_tmp)]
        p = self._popen(cmd)  # 中止ボタンで止められるよう、他の処理と同じ方法で起動する
        for _ in p.stdout:
            pass
        code = p.wait()
        if code != 0 or not out_tmp.is_file():
            out_tmp.unlink(missing_ok=True)
            return False
        os.replace(out_tmp, path)  # 同じフォルダ内なので確実に置き換えられる
        return True

    # ---------- 切り出し開始位置の映像をカバー画像にする ----------
    def _make_frame_covers(self, frame_jobs: list[dict], batch: dict) -> int:
        """完成した各音声ファイルのカバー画像を、切り出し開始位置の映像に差し替える。

        失敗した件数を返す。失敗しても音声ファイルは元のサムネイル付きのまま残る。
        """
        flt = COVER_FILTERS.get(batch["cover_shape"])
        start = batch["sec_start"] or 0.0
        cookie_args = self._cookie_args(batch)
        failed = 0
        total = len(frame_jobs)
        for i, job in enumerate(frame_jobs, 1):
            if self.cancelled:
                break
            self.q.put(("status", f"カバー画像を作成しています…（{i}/{total}）"))
            try:
                ok = self._embed_frame_cover(job, start, flt, cookie_args)
            except Exception:
                ok = False
            if not ok and not self.cancelled:
                failed += 1
        return failed

    def _embed_frame_cover(self, job: dict, start: float, flt: str | None,
                           cookie_args: list[str] | None = None) -> bool:
        audio = Path(job["filepath"])
        url = job.get("webpage_url")
        if not audio.is_file() or not url:
            return False

        with tempfile.TemporaryDirectory(dir=runtime.app_dir()) as td:
            td = Path(td)

            # 1) 開始位置から2秒だけ映像を取得する。
            #    認証や接続の細部を yt-dlp 自身に任せるため、動画URLの直接取得ではなく
            #    yt-dlp の区間ダウンロードを使う。--force-keyframes-at-cuts により、
            #    直前のキーフレームではなく指定した時刻ちょうどから始まる。
            p = self._popen([
                str(runtime.YTDLP),
                "--encoding", "utf-8",
                "--ffmpeg-location", str(runtime.BIN_DIR),
                "--no-playlist",
                "-f", VIDEO_FORMAT_SELECTOR,
                "--download-sections", f"*{_fmt_seconds(start)}-{_fmt_seconds(start + 2)}",
                "--force-keyframes-at-cuts",
                "-o", str(td / "clip.%(ext)s"),
                "--newline", "--no-colors", "--no-warnings",
                *(cookie_args or []),
                url,
            ])
            for _ in p.stdout:  # パイプが詰まらないよう読み捨てる
                pass
            p.wait()
            if self.cancelled:
                return False
            clips = [f for f in td.glob("clip.*") if f.suffix not in (".part", ".ytdl")]
            if not clips:
                return False

            # 2) 先頭の1コマを、選んだ形(全体表示/切り抜き)に整えて画像にする。
            cover = td / "cover.jpg"
            cmd = [str(runtime.FFMPEG), "-v", "error", "-y", "-i", str(clips[0]), "-frames:v", "1"]
            if flt:
                cmd += ["-vf", flt]
            cmd += ["-q:v", "2", str(cover)]
            r = subprocess.run(cmd, capture_output=True, timeout=120, **runtime.no_window_kwargs())
            if r.returncode != 0 or not cover.is_file():
                return False

            # 3) 既存のカバー(元のサムネイル)を外して、この画像に差し替える。
            #    -map 0:a で音声だけを引き継ぎ、曲情報(タグ)は -map_metadata 0 で保持する。
            out_tmp = audio.with_name(audio.stem + ".covertmp.m4a")
            cmd = [
                str(runtime.FFMPEG), "-v", "error", "-y",
                "-i", str(audio), "-i", str(cover),
                "-map", "0:a", "-map", "1:v", "-c", "copy",
                "-map_metadata", "0",
                "-disposition:v:0", "attached_pic",
                str(out_tmp),
            ]
            r = subprocess.run(cmd, capture_output=True, timeout=120, **runtime.no_window_kwargs())
            if r.returncode != 0 or not out_tmp.is_file():
                out_tmp.unlink(missing_ok=True)
                return False
            os.replace(out_tmp, audio)  # 同じフォルダ内なので確実に置き換えられる
            return True

    def _handle_line(self, line: str, done_files: list[dict] | None = None):
        if line.startswith("FILEINFO "):
            # 完成した音声ファイルのパス・動画URL・元の音声コーデック(JSON)。後処理で使う。
            if done_files is not None:
                try:
                    info = json.loads(line[len("FILEINFO "):])
                    if info.get("filepath"):
                        done_files.append(info)
                except ValueError:
                    pass
            return
        if PROG_RE.match(line):
            parts = line.split("|")
            if len(parts) >= 5:
                pct_s, speed, eta = parts[1], parts[2], parts[3]
                # タイトル自体に "|" が含まれていても欠けないよう、残りを結合する。
                title = _tk_safe("|".join(parts[4:]))
                try:
                    pct = float(pct_s.strip().rstrip("%"))
                except ValueError:
                    # 時間の切り出し中などは割合が取れない(N/A)ことがある。
                    self.q.put(("status", f"{title[:40]}  取得中…"))
                    return
                self.q.put(("prog", pct,
                            f"{title[:40]}  {pct:5.1f}%  {speed}  残り {eta}"))
        elif "[ExtractAudio]" in line or "Destination" in line:
            self.q.put(("status", "音声を変換しています…"))
        elif line.startswith("ERROR"):
            self.q.put(("status", _tk_safe(line[:90])))

    def _cancel(self):
        self.cancelled = True
        self.cancel_btn["state"] = "disabled"
        self.status["text"] = "中止しています…"
        # 残っているキュー項目も処理せずに捨てる。
        try:
            while True:
                self.batch_queue.get_nowait()
        except queue.Empty:
            pass
        if self.proc:
            threading.Thread(
                target=runtime.kill_process_tree, args=(self.proc,), daemon=True
            ).start()

    def _poll(self):
        try:
            while True:
                kind, *rest = self.q.get_nowait()
                if kind == "prog":
                    self.bar["value"] = rest[0]
                    self.status["text"] = rest[1]
                elif kind == "status":
                    self.status["text"] = rest[0]
                elif kind == "batch_start":
                    as_playlist = rest[0]
                    self.bar["value"] = 0
                    self.status["text"] = (
                        "再生リストを取得しています…" if as_playlist else "取得しています…"
                    )
                elif kind == "item_done":
                    msg, success = rest
                    self.status["text"] = msg
                    self.bar["value"] = 0
                    if not success and not self.cancelled:
                        # 失敗しても次のキュー項目があれば続けて処理されるため、
                        # ここでは表示だけ更新し、URL欄のクリアは行わない。
                        pass
                elif kind == "queue_empty":
                    self.cancel_btn["state"] = "disabled"
                    token = self._run_token
                    self.after(3000, lambda t=token: self._reset_status_if_idle(t))
        except queue.Empty:
            pass
        self.after(100, self._poll)

    def _reset_status_if_idle(self, token: int):
        # 待っている間に次のダウンロードが始まっていたら(トークンが変わっていたら)
        # その進捗表示を上書きしないようにする。
        if token == self._run_token:
            self.status["text"] = "準備完了"


if __name__ == "__main__":
    App().mainloop()
