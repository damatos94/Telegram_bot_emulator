#!/usr/bin/env python3
"""
tg_bot_emulator.py — эмулятор Telegram-чата для локального тестирования ботов,
написанных на pyTelegramBotAPI (import telebot).

ИДЕЯ:
Мы подсовываем в sys.modules собственный поддельный модуль "telebot" ДО того,
как импортируется код пользователя. Всё, что обращается к telebot.TeleBot(...),
декораторам @bot.message_handler(...), bot.send_message(...) и т.д. — работает
с поддельным модулем и рисует сообщения в окне GUI вместо реальных запросов
к api.telegram.org. Сам bot.py может свободно использовать requests/urllib и
любые другие HTTP-библиотеки для СВОИХ api — эти вызовы реально уходят в интернет.

ИСТОЧНИК БОТА:
- можно указать один .py-файл;
- можно указать ПАПКУ с ботом или ZIP-архив: папка добавляется в sys.path
  (работают import handlers / from config import ...), эмулятор делает chdir
  в папку бота (находятся .env, data.json и т.п.);
- точка входа ищется так: bot.py / main.py / app.py / run.py, иначе первый
  .py в корне, где встречается "TeleBot(";
- при перезагрузке модули из папки бота вычищаются из sys.modules.

ДИЗАЙН:
- сообщения бота — без фона, прямо на фоне чата;
- сообщения пользователя — пузырь с фоном и рамкой;
- inline-кнопки — отдельными блоками с зазорами, как в Telegram, прямо в чате;
- главное меню (reply-клавиатура) — внизу, хранится весь сеанс, сворачивается ☰/✕;
- светлая/тёмная тема; после загрузки бота автоматически отправляется /start.

ЗАПУСК:
python tg_bot_emulator.py
Дальше: Файл -> Загрузить бота (файл / ZIP)... или Файл -> Загрузить бота из папки...
"""

import sys
import os
import re
import io
import time
import types
import queue
import shutil
import zipfile
import tempfile
import traceback
import threading
import importlib.util
import contextlib
import urllib.request
import logging
import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog, font as tkfont

try:
    from PIL import Image, ImageTk
    _PIL_OK = True
except Exception:
    _PIL_OK = False


# ============================================================================
# 1. ПОДДЕЛЬНЫЙ МОДУЛЬ telebot
# ============================================================================

_ACTIVE_GUI = {"gui": None}  # заполняется при старте GUI


# ---------- типы (telebot.types) ----------

class Chat:
    def __init__(self, id, type="private", first_name="Пользователь", username="test_user", title=None):
        self.id = id
        self.type = type
        self.first_name = first_name
        self.last_name = None
        self.username = username
        self.title = title


class User:
    def __init__(self, id, first_name="Пользователь", username="test_user", is_bot=False):
        self.id = id
        self.first_name = first_name
        self.last_name = None
        self.username = username
        self.is_bot = is_bot
        self.language_code = "ru"


class Message:
    _counter = 1

    def __init__(self, text, chat, from_user, content_type="text", **kw):
        self.message_id = Message._counter
        Message._counter += 1
        self.text = text
        self.caption = kw.get("caption")
        self.chat = chat
        self.from_user = from_user
        self.content_type = content_type
        self.date = int(time.time())
        self.photo = kw.get("photo")
        self.document = kw.get("document")
        self.reply_to_message = kw.get("reply_to_message")
        self.json = {}


class CallbackQuery:
    _counter = 1

    def __init__(self, data, message, from_user):
        self.id = str(CallbackQuery._counter)
        CallbackQuery._counter += 1
        self.data = data
        self.message = message
        self.from_user = from_user


class ReplyKeyboardMarkup:
    def __init__(self, resize_keyboard=False, one_time_keyboard=False, row_width=3, **kw):
        self.rows = []
        self.row_width = row_width

    def add(self, *args, **kw):
        row_width = kw.get("row_width", self.row_width)
        labels = [a.text if hasattr(a, "text") else str(a) for a in args]
        for i in range(0, len(labels), row_width):
            self.rows.append(labels[i:i + row_width])
        return self

    def row(self, *args):
        self.rows.append([a.text if hasattr(a, "text") else str(a) for a in args])
        return self


class KeyboardButton:
    def __init__(self, text, **kw):
        self.text = text


class ReplyKeyboardRemove:
    def __init__(self, **kw):
        self.rows = []


class ForceReply:
    def __init__(self, selective=False, input_field_placeholder=None, **kw):
        self.selective = selective
        self.input_field_placeholder = input_field_placeholder
        self.rows = []


class InlineKeyboardMarkup:
    def __init__(self, row_width=3, **kw):
        self.rows = []
        self.row_width = row_width

    def add(self, *args, **kw):
        row_width = kw.get("row_width", self.row_width)
        for i in range(0, len(args), row_width):
            self.rows.append(list(args[i:i + row_width]))
        return self

    def row(self, *args):
        self.rows.append(list(args))
        return self


class InlineKeyboardButton:
    def __init__(self, text, url=None, callback_data=None, **kw):
        self.text = text
        self.url = url
        self.callback_data = callback_data


# ---------- сам TeleBot ----------

def _resolve_binary(source):
    try:
        if isinstance(source, (bytes, bytearray)):
            return bytes(source)

        if hasattr(source, "read"):
            data = source.read()
            try:
                source.seek(0)
            except Exception:
                pass
            return data

        if isinstance(source, str):
            if source.startswith("http://") or source.startswith("https://"):
                req = urllib.request.Request(source, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=10) as resp:
                    return resp.read()

            if os.path.exists(source):
                with open(source, "rb") as f:
                    return f.read()
    except Exception:
        return None

    return None


class TeleBot:
    instances = []

    def __init__(self, token, parse_mode=None, **kw):
        self.token = token
        self.parse_mode = parse_mode
        self.message_handlers = []
        self.callback_query_handlers = []
        self._next_step_handlers = {}
        self.gui = _ACTIVE_GUI["gui"]
        TeleBot.instances.append(self)

        if self.gui:
            self.gui.register_bot(self)

    # ---- регистрация хэндлеров ----

    def message_handler(self, commands=None, regexp=None, func=None, content_types=None, **kw):
        def decorator(handler):
            self.message_handlers.append({
                "commands": commands,
                "regexp": regexp,
                "func": func,
                "content_types": content_types or ["text"],
                "handler": handler,
            })
            return handler
        return decorator

    def register_message_handler(self, callback, commands=None, regexp=None, func=None,
                                 content_types=None, **kw):
        self.message_handlers.append({
            "commands": commands, "regexp": regexp, "func": func,
            "content_types": content_types or ["text"], "handler": callback,
        })

    def callback_query_handler(self, func=None, **kw):
        def decorator(handler):
            self.callback_query_handlers.append({"func": func, "handler": handler})
            return handler
        return decorator

    def register_callback_query_handler(self, callback, func=None, **kw):
        self.callback_query_handlers.append({"func": func, "handler": callback})

    def register_next_step_handler(self, message, callback, *args, **kwargs):
        self._next_step_handlers[message.chat.id] = (callback, args, kwargs)

    def register_next_step_handler_by_chat_id(self, chat_id, callback, *args, **kwargs):
        self._next_step_handlers[chat_id] = (callback, args, kwargs)

    def clear_step_handler(self, message):
        self._next_step_handlers.pop(message.chat.id, None)

    def clear_step_handler_by_chat_id(self, chat_id):
        self._next_step_handlers.pop(chat_id, None)

    # ---- отправка ----

    def send_message(self, chat_id, text, reply_markup=None, parse_mode=None, **kw):
        if self.gui:
            self.gui.display_outgoing(text, reply_markup)
        return Message(text, Chat(chat_id), User(0, "Бот", "bot", True))

    def reply_to(self, message, text, **kw):
        return self.send_message(message.chat.id, text, **kw)

    def edit_message_text(self, text, chat_id=None, message_id=None, reply_markup=None, **kw):
        if self.gui:
            self.gui.display_outgoing(f"(ред.) {text}", reply_markup)
        return Message(text, Chat(chat_id), User(0, "Бот", "bot", True))

    def edit_message_reply_markup(self, chat_id=None, message_id=None, reply_markup=None, **kw):
        if self.gui:
            self.gui.edit_reply_markup(reply_markup)

    def answer_callback_query(self, callback_query_id, text=None, show_alert=False, **kw):
        if text and self.gui:
            self.gui.display_system(("[всплывашка] " if not show_alert else "[алерт] ") + text)

    def send_photo(self, chat_id, photo, caption=None, reply_markup=None, **kw):
        data = _resolve_binary(photo)
        if self.gui:
            self.gui.display_outgoing_photo(
                data,
                caption or (photo if isinstance(photo, str) else None),
                reply_markup
            )

    def send_document(self, chat_id, document, caption=None, reply_markup=None, **kw):
        name = document if isinstance(document, str) else getattr(document, "name", "документ")
        if self.gui:
            self.gui.display_outgoing(f"📎 {caption or name}", reply_markup)

    def send_chat_action(self, chat_id, action, **kw):
        if self.gui:
            self.gui.display_system(f"... {action}")

    def delete_message(self, chat_id, message_id, **kw):
        pass

    def get_me(self):
        return User(123456789, "ТестБот", "test_bot", True)

    def polling(self, *a, **kw):
        pass

    def infinity_polling(self, *a, **kw):
        pass

    def stop_polling(self, *a, **kw):
        pass

    # ---- диспетчеризация ----

    def _matches(self, h, msg):
        if h["commands"]:
            if not (msg.text and msg.text.startswith("/")):
                return False
            cmd = msg.text.split()[0][1:].split("@")[0]
            if cmd not in h["commands"]:
                return False

        if h["regexp"]:
            if not msg.text or not re.match(h["regexp"], msg.text):
                return False

        if h["content_types"] and msg.content_type not in h["content_types"]:
            return False

        if h["func"]:
            try:
                if not h["func"](msg):
                    return False
            except Exception:
                return False

        return True

    def dispatch_message(self, msg):
        for h in self.message_handlers:
            if self._matches(h, msg):
                h["handler"](msg)
                return True
        return False

    def dispatch_callback(self, cq):
        for h in self.callback_query_handlers:
            if h["func"] is None or h["func"](cq):
                h["handler"](cq)
                return True
        return False


# ---------- util ----------

def _quick_markup(values, row_width=2):
    markup = InlineKeyboardMarkup(row_width=row_width)
    btns = [InlineKeyboardButton(text=t, **kw) for t, kw in values.items()]
    for i in range(0, len(btns), row_width):
        markup.row(*btns[i:i + row_width])
    return markup


def _antiflood(function, *args, **kwargs):
    return function(*args, **kwargs)


def _install_fake_telebot():
    """Регистрирует поддельный пакет telebot в sys.modules."""
    telebot_mod = types.ModuleType("telebot")
    types_mod = types.ModuleType("telebot.types")
    util_mod = types.ModuleType("telebot.util")
    apihelper_mod = types.ModuleType("telebot.apihelper")

    for name, obj in [
        ("Chat", Chat),
        ("User", User),
        ("Message", Message),
        ("CallbackQuery", CallbackQuery),
        ("ReplyKeyboardMarkup", ReplyKeyboardMarkup),
        ("KeyboardButton", KeyboardButton),
        ("ReplyKeyboardRemove", ReplyKeyboardRemove),
        ("ForceReply", ForceReply),
        ("InlineKeyboardMarkup", InlineKeyboardMarkup),
        ("InlineKeyboardButton", InlineKeyboardButton),
    ]:
        setattr(types_mod, name, obj)

    util_mod.quick_markup = _quick_markup
    util_mod.antiflood = _antiflood

    apihelper_mod.API_URL = "https://api.telegram.org/bot{0}/{1}"
    apihelper_mod.proxy = None
    apihelper_mod.session = None

    telebot_mod.TeleBot = TeleBot
    telebot_mod.types = types_mod
    telebot_mod.util = util_mod
    telebot_mod.apihelper = apihelper_mod
    telebot_mod.logger = logging.getLogger("telebot")

    sys.modules["telebot"] = telebot_mod
    sys.modules["telebot.types"] = types_mod
    sys.modules["telebot.util"] = util_mod
    sys.modules["telebot.apihelper"] = apihelper_mod


# ---------- заглушка для BOT_TOKEN / API-ключей ----------

_DUMMY_SECRET = "TEST_DUMMY_VALUE_0000000000"

_COMMON_TOKEN_VARS = [
    "BOT_TOKEN",
    "TELEGRAM_TOKEN",
    "TELEGRAM_BOT_TOKEN",
    "TG_TOKEN",
    "TOKEN",
    "API_TOKEN",
    "API_KEY",
    "OPENAI_API_KEY",
    "LM_STUDIO_API_KEY",
]


def _looks_like_secret(name):
    name = name.upper()
    return any(part in name for part in ("TOKEN", "API_KEY", "APIKEY", "SECRET"))


@contextlib.contextmanager
def _fake_secrets_env():
    added = []
    for name in _COMMON_TOKEN_VARS:
        if name not in os.environ:
            os.environ[name] = _DUMMY_SECRET
            added.append(name)

    orig_getenv = os.getenv
    orig_environ_get = os.environ.get

    def patched_getenv(key, default=None):
        val = orig_getenv(key, None)
        if val is not None:
            return val
        if _looks_like_secret(str(key)):
            return _DUMMY_SECRET
        return default

    def patched_environ_get(key, default=None):
        val = orig_environ_get(key, None)
        if val is not None:
            return val
        if _looks_like_secret(str(key)):
            return _DUMMY_SECRET
        return default

    os.getenv = patched_getenv
    os.environ.get = patched_environ_get

    try:
        yield
    finally:
        os.getenv = orig_getenv
        os.environ.get = orig_environ_get
        for name in added:
            os.environ.pop(name, None)


# ============================================================================
# 2. GUI
# ============================================================================

FONT_FAMILY = "Segoe UI"

COMMAND_RE = re.compile(r"/[A-Za-z0-9_]+(?:@[A-Za-z0-9_]+)?")

SCROLL_DELAY_MS = 100
AUTOSTART_DELAY_MS = 300

THEMES = {
    "light": {
        "bg": "#e7ebf0",
        "chat_bg": "#d6e4f0",
        "header_bg": "#3b82c4",
        "header_text": "#ffffff",
        "header_sub": "#d7e8fa",
        "error": "#ffd7d7",
        "inline_btn": "#c3d3e3",
        "inline_active": "#b3c7da",
        "bubble_user": "#dcf8c6",
        "text": "#1b1e22",
        "sys": "#6d7885",
        "link": "#168acd",
        "border": "#c7d0da",
        "keyboard_bg": "#f0f3f7",
        "button_bg": "#ffffff",
        "button_fg": "#1b1e22",
        "button_active": "#d9e2ea",
        "primary_bg": "#3b82c4",
        "primary_fg": "#ffffff",
        "primary_active": "#2f6ba0",
        "entry_bg": "#ffffff",
        "entry_fg": "#1b1e22",
        "scroll_bg": "#c7d0da",
        "scroll_active": "#a9b4c0",
        "menu_bg": "#ffffff",
        "menu_fg": "#1b1e22",
    },
    "dark": {
        "bg": "#0e1621",
        "chat_bg": "#0e1621",
        "header_bg": "#17212b",
        "header_text": "#f5f5f5",
        "header_sub": "#8fa3b8",
        "error": "#ff8080",
        "inline_btn": "#182533",
        "inline_active": "#22334a",
        "bubble_user": "#2b5278",
        "text": "#f5f5f5",
        "sys": "#708499",
        "link": "#4bc0ff",
        "border": "#232e3c",
        "keyboard_bg": "#17212b",
        "button_bg": "#2b3a4d",
        "button_fg": "#e7f3ff",
        "button_active": "#37485e",
        "primary_bg": "#2ea6ff",
        "primary_fg": "#ffffff",
        "primary_active": "#1e91e8",
        "entry_bg": "#17212b",
        "entry_fg": "#f5f5f5",
        "scroll_bg": "#2b3a4d",
        "scroll_active": "#3b4d63",
        "menu_bg": "#17212b",
        "menu_fg": "#f5f5f5",
    },
}


class EmulatorGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("Telegram Bot Emulator")
        self.root.configure(bg=THEMES["light"]["bg"])
        self.root.geometry("500x720")

        _ACTIVE_GUI["gui"] = self

        self.bot = None
        self.bot_source = None     # что выбрал пользователь: .py / папка / .zip
        self._bot_dir = None       # реальная папка с кодом бота
        self._tmp_dir = None       # временная папка распаковки ZIP
        self._entry_names = []     # имена загруженных entry-модулей

        self.chat_id = 111111
        self.user = User(self.chat_id, "Пользователь", "test_user")

        self.theme = "light"
        self.p = THEMES[self.theme]

        self.active_markup = None
        self.kb_user_hidden = False
        self.force_reply_placeholder = None

        self._inline_frames = []
        self._last_inline_frame = None

        self.last_bot_text = ""
        self._photo_refs = []

        self._theme_buttons = []
        self._menus = []

        self._status_text = "Бот не загружен"
        self._status_ok = True

        available = set(tkfont.families())
        self.base_font_name = FONT_FAMILY if FONT_FAMILY in available else "TkDefaultFont"

        self._build_menu()
        self._build_widgets()
        self._build_context_menu()
        self.apply_theme()

        self.entry.focus_set()

    # ---------------- UI: меню ----------------

    def _build_menu(self):
        menubar = tk.Menu(self.root)

        filemenu = tk.Menu(menubar, tearoff=0)
        filemenu.add_command(label="Загрузить бота (файл / ZIP)...", command=self.load_bot_dialog)
        filemenu.add_command(label="Загрузить бота из папки...", command=self.load_bot_dir_dialog)
        filemenu.add_command(label="Перезагрузить бота", command=self.reload_bot)
        filemenu.add_separator()
        filemenu.add_command(label="Выход", command=self.root.quit)

        botmenu = tk.Menu(menubar, tearoff=0)
        botmenu.add_command(label="Очистить чат", command=self.clear_chat)
        botmenu.add_command(label="Сменить пользователя...", command=self.edit_user_dialog)

        viewmenu = tk.Menu(menubar, tearoff=0)
        viewmenu.add_command(label="Переключить тему", command=self.toggle_theme)

        menubar.add_cascade(label="Файл", menu=filemenu)
        menubar.add_cascade(label="Бот", menu=botmenu)
        menubar.add_cascade(label="Вид", menu=viewmenu)

        self.menubar = menubar
        self.filemenu = filemenu
        self.botmenu = botmenu
        self.viewmenu = viewmenu

        self._menus.extend([menubar, filemenu, botmenu, viewmenu])
        self.root.config(menu=menubar)

    def _build_context_menu(self):
        self.chat_menu = tk.Menu(self.root, tearoff=0)
        self.chat_menu.add_command(label="Копировать", command=self.copy_selected)
        self.chat_menu.add_command(label="Выделить всё", command=self.select_all_chat)
        self._menus.append(self.chat_menu)

    # ---------------- UI: базовые элементы ----------------

    def _mkbutton(self, parent, text, command, primary=False, small=False, track=True, width=None):
        p = self.p
        kind = "primary" if primary else "secondary"

        bg = p["primary_bg"] if primary else p["button_bg"]
        fg = p["primary_fg"] if primary else p["button_fg"]
        active_bg = p["primary_active"] if primary else p["button_active"]

        opts = {}
        if width is not None:
            opts["width"] = width

        btn = tk.Button(
            parent,
            text=text,
            command=command,
            bg=bg,
            fg=fg,
            activebackground=active_bg,
            activeforeground=fg,
            disabledforeground=p["sys"],
            relief="flat",
            bd=0,
            cursor="hand2",
            font=(self.base_font_name, 9 if small else 10),
            padx=10 if not small else 8,
            pady=5 if not small else 3,
            **opts
        )

        if track:
            self._theme_buttons.append((btn, kind))

        return btn

    def _build_widgets(self):
        self.root.columnconfigure(0, weight=1)
        self.root.rowconfigure(1, weight=1)

        # ---- шапка ----
        self.header = tk.Frame(self.root, bg=self.p["header_bg"])
        self.header.grid(row=0, column=0, sticky="ew")
        self.header.columnconfigure(0, weight=1)

        self.title_lbl = tk.Label(
            self.header,
            text="Telegram Bot Emulator",
            bg=self.p["header_bg"],
            fg=self.p["header_text"],
            font=(self.base_font_name, 12, "bold"),
            anchor="w"
        )
        self.title_lbl.grid(row=0, column=0, sticky="ew", padx=12, pady=(8, 0))

        self.status_lbl = tk.Label(
            self.header,
            text=self._status_text,
            bg=self.p["header_bg"],
            fg=self.p["header_sub"],
            font=(self.base_font_name, 9),
            anchor="w"
        )
        self.status_lbl.grid(row=1, column=0, sticky="ew", padx=12, pady=(0, 8))

        self.theme_btn = tk.Button(
            self.header,
            text="🌙",
            command=self.toggle_theme,
            bg=self.p["header_bg"],
            fg=self.p["header_text"],
            activebackground=self.p["header_bg"],
            activeforeground=self.p["header_text"],
            relief="flat",
            bd=0,
            cursor="hand2",
            font=(self.base_font_name, 11),
            padx=8,
            pady=2
        )
        self.theme_btn.grid(row=0, column=1, rowspan=2, padx=8, pady=6, sticky="e")
        self._theme_buttons.append((self.theme_btn, "header"))

        # ---- лента чата ----
        self.chat_wrap = tk.Frame(self.root, bg=self.p["bg"])
        self.chat_wrap.grid(row=1, column=0, sticky="nsew")
        self.chat_wrap.rowconfigure(0, weight=1)
        self.chat_wrap.columnconfigure(0, weight=1)

        self.chat_area = tk.Text(
            self.chat_wrap,
            state="normal",
            wrap="word",
            bg=self.p["chat_bg"],
            fg=self.p["text"],
            relief="flat",
            bd=0,
            padx=10,
            pady=8,
            font=(self.base_font_name, 10),
            spacing1=2,
            spacing3=2,
            insertwidth=0,
            insertofftime=0,
            exportselection=True,
            cursor="arrow",
            undo=False
        )

        self.chat_scroll = tk.Scrollbar(self.chat_wrap, orient="vertical", command=self.chat_area.yview)
        self.chat_area.configure(yscrollcommand=self.chat_scroll.set)

        self.chat_area.grid(row=0, column=0, sticky="nsew", padx=(6, 0), pady=6)
        self.chat_scroll.grid(row=0, column=1, sticky="ns", pady=6, padx=(0, 6))

        self.chat_area.tag_config(
            "bot",
            foreground=self.p["text"],
            lmargin1=6, lmargin2=6, rmargin=70,
            spacing1=6, spacing3=6,
            font=(self.base_font_name, 10)
        )

        self.chat_area.tag_config(
            "user",
            background=self.p["bubble_user"],
            foreground=self.p["text"],
            borderwidth=2,
            relief="groove",
            lmargin1=70, lmargin2=70, rmargin=6,
            spacing1=6, spacing3=6,
            font=(self.base_font_name, 10)
        )

        self.chat_area.tag_config(
            "sys",
            justify="center",
            foreground=self.p["sys"],
            font=(self.base_font_name, 8, "italic"),
            spacing1=6, spacing3=6
        )

        self.chat_area.tag_config(
            "inline",
            lmargin1=6, lmargin2=6, rmargin=70,
            spacing1=4, spacing3=8
        )

        self.chat_area.tag_config("cmd", foreground=self.p["link"], underline=True)
        self.chat_area.tag_raise("cmd")

        self.chat_area.bind("<Key>", self._on_chat_key)
        self.chat_area.bind("<Button-2>", lambda e: "break")
        self.chat_area.bind("<ButtonRelease-2>", lambda e: "break")
        self.chat_area.bind("<Button-3>", self._show_chat_menu)
        self.chat_area.bind("<Button-1>", self._on_chat_button1)
        self.chat_area.bind("<Motion>", self._on_chat_motion)

        # ---- разделитель между чатом и главным меню ----
        self.kb_separator = tk.Frame(self.root, height=2, bg=self.p["border"], bd=0, highlightthickness=0)
        self.kb_separator.grid(row=2, column=0, sticky="ew")
        self.kb_separator.grid_remove()

        # ---- панель главного меню (reply-клавиатура) ----
        self.kb_container = tk.Frame(self.root, bg=self.p["keyboard_bg"])
        self.kb_container.grid(row=3, column=0, sticky="ew", padx=6, pady=(4, 4))
        self.kb_container.grid_remove()

        self.kb_canvas = tk.Canvas(
            self.kb_container,
            height=0,
            highlightthickness=0,
            bg=self.p["keyboard_bg"],
            bd=0
        )

        self.kb_scroll = tk.Scrollbar(self.kb_container, orient="vertical", command=self.kb_canvas.yview)
        self.kb_frame = tk.Frame(self.kb_canvas, bg=self.p["keyboard_bg"])

        self.kb_frame.bind("<Configure>", lambda e: self._update_kb_canvas())

        self._kb_window_id = self.kb_canvas.create_window((0, 0), window=self.kb_frame, anchor="nw")

        self.kb_canvas.bind(
            "<Configure>",
            lambda e: self.kb_canvas.itemconfig(self._kb_window_id, width=e.width)
        )

        self.kb_canvas.configure(yscrollcommand=self.kb_scroll.set)
        self.kb_canvas.pack(side="left", fill="both", expand=True)

        self._kb_scroll_visible = False

        self._bind_wheel(self.kb_canvas)
        self._bind_wheel(self.kb_frame)

        # ---- подсказка ----
        self.hint_lbl = tk.Label(
            self.root,
            text="",
            bg=self.p["bg"],
            fg=self.p["sys"],
            anchor="w",
            font=(self.base_font_name, 9, "italic"),
            padx=8
        )
        self.hint_lbl.grid(row=4, column=0, sticky="ew")
        self.hint_lbl.grid_remove()

        # ---- строка ввода ----
        self.bottom = tk.Frame(self.root, bg=self.p["bg"])
        self.bottom.grid(row=5, column=0, sticky="ew", padx=6, pady=8)
        self.bottom.columnconfigure(1, weight=1)

        self.start_btn = self._mkbutton(self.bottom, "/start", self.send_start, track=True)
        self.start_btn.grid(row=0, column=0, padx=(0, 6))

        self.entry_wrap = tk.Frame(self.bottom, bg=self.p["border"])
        self.entry_wrap.grid(row=0, column=1, sticky="ew")

        self.entry = tk.Entry(
            self.entry_wrap,
            relief="flat",
            bd=0,
            font=(self.base_font_name, 10),
            bg=self.p["entry_bg"],
            fg=self.p["entry_fg"],
            insertbackground=self.p["entry_fg"]
        )
        self.entry.pack(fill="both", expand=True, padx=1, pady=1, ipady=6)
        self.entry.bind("<Return>", lambda e: self.on_send())

        self.menu_btn = self._mkbutton(self.bottom, "☰", self.toggle_menu, track=True, width=3)
        self.menu_btn.grid(row=0, column=2, padx=(6, 0))
        self.menu_btn.config(state="disabled")

        self.send_btn = self._mkbutton(self.bottom, "➤", self.on_send, primary=True, track=True, width=3)
        self.send_btn.grid(row=0, column=3, padx=(6, 0))

        self.root.after(0, self._ensure_min_window_size)

    # ---------------- темы ----------------

    def toggle_theme(self):
        self.theme = "dark" if self.theme == "light" else "light"
        self.apply_theme()

    def apply_theme(self):
        self.p = THEMES[self.theme]
        p = self.p

        self.root.configure(bg=p["bg"])

        self.header.config(bg=p["header_bg"])
        self.title_lbl.config(bg=p["header_bg"], fg=p["header_text"])
        self.status_lbl.config(bg=p["header_bg"])
        self.set_status(self._status_text, self._status_ok)

        self.theme_btn.config(
            bg=p["header_bg"],
            activebackground=p["header_bg"],
            fg=p["header_text"],
            activeforeground=p["header_text"],
            text="🌙" if self.theme == "light" else "☀️"
        )

        self.chat_wrap.config(bg=p["bg"])
        self.chat_area.config(bg=p["chat_bg"], fg=p["text"], insertbackground=p["text"])

        self.chat_area.tag_config(
            "bot",
            background="",
            foreground=p["text"],
            lmargin1=6, lmargin2=6, rmargin=70,
            spacing1=6, spacing3=6,
            font=(self.base_font_name, 10)
        )

        self.chat_area.tag_config(
            "user",
            background=p["bubble_user"],
            foreground=p["text"],
            borderwidth=2,
            relief="groove",
            lmargin1=70, lmargin2=70, rmargin=6,
            spacing1=6, spacing3=6,
            font=(self.base_font_name, 10)
        )

        self.chat_area.tag_config(
            "sys",
            justify="center",
            foreground=p["sys"],
            font=(self.base_font_name, 8, "italic"),
            spacing1=6, spacing3=6
        )

        self.chat_area.tag_config(
            "inline",
            lmargin1=6, lmargin2=6, rmargin=70,
            spacing1=4, spacing3=8
        )

        self.chat_area.tag_config("cmd", foreground=p["link"], underline=True)

        for sb in (self.chat_scroll, self.kb_scroll):
            sb.config(
                bg=p["scroll_bg"],
                troughcolor=p["chat_bg"],
                activebackground=p["scroll_active"],
                highlightthickness=0,
                bd=0
            )

        self.kb_separator.config(bg=p["border"])
        self.kb_container.config(bg=p["keyboard_bg"])
        self.kb_canvas.config(bg=p["keyboard_bg"])
        self.kb_frame.config(bg=p["keyboard_bg"])

        self.hint_lbl.config(bg=p["bg"], fg=p["sys"])

        self.bottom.config(bg=p["bg"])
        self.entry_wrap.config(bg=p["border"])
        self.entry.config(bg=p["entry_bg"], fg=p["entry_fg"], insertbackground=p["entry_fg"])

        for btn, kind in self._theme_buttons:
            if kind == "primary":
                bg = p["primary_bg"]; fg = p["primary_fg"]; active_bg = p["primary_active"]
            elif kind == "header":
                bg = p["header_bg"]; fg = p["header_text"]; active_bg = p["header_bg"]
            else:
                bg = p["button_bg"]; fg = p["button_fg"]; active_bg = p["button_active"]

            btn.config(
                bg=bg, fg=fg,
                activebackground=active_bg, activeforeground=fg,
                disabledforeground=p["sys"]
            )

        for outer in self._inline_frames:
            self._restyle_inline_frame(outer)

        for menu in self._menus:
            try:
                menu.config(
                    bg=p["menu_bg"],
                    fg=p["menu_fg"],
                    activebackground=p["primary_bg"],
                    activeforeground=p["primary_fg"]
                )
            except Exception:
                pass

        self._build_keyboard_widgets(self.active_markup)
        self._update_kb_panel()

    def set_status(self, text, ok=True):
        self._status_text = text
        self._status_ok = ok
        if hasattr(self, "status_lbl"):
            fg = self.p["header_sub"] if ok else self.p["error"]
            self.status_lbl.config(text=text, fg=fg, bg=self.p["header_bg"])

    # ---------------- размер окна / прокрутка ----------------

    def _ensure_min_window_size(self):
        self.root.update_idletasks()

        req_w = self.root.winfo_reqwidth()
        req_h = self.root.winfo_reqheight()

        min_w = max(420, req_w)
        min_h = max(380, req_h)

        self.root.minsize(min_w, min_h)

        cur_w = self.root.winfo_width()
        cur_h = self.root.winfo_height()

        if cur_h < min_h or cur_w < min_w:
            self.root.geometry(f"{max(cur_w, min_w)}x{max(cur_h, min_h)}")

    def _scroll_chat_end(self, delay=SCROLL_DELAY_MS):
        def _do():
            try:
                self.root.update_idletasks()
                self.chat_area.see("end")
            except Exception:
                pass

        self.root.after(delay, _do)

    # ---------------- загрузка бота: файл / папка / ZIP ----------------

    def load_bot_dialog(self):
        path = filedialog.askopenfilename(
            filetypes=[
                ("Бот (Python или ZIP)", "*.py *.zip"),
                ("Python файл", "*.py"),
                ("ZIP архив", "*.zip"),
            ]
        )
        if path:
            self._load_bot_source(path)

    def load_bot_dir_dialog(self):
        d = filedialog.askdirectory(title="Выберите папку с ботом")
        if d:
            self._load_bot_source(d)

    def reload_bot(self):
        if not self.bot_source:
            messagebox.showinfo("Инфо", "Сначала загрузите бота")
            return
        self._load_bot_source(self.bot_source)

    def _load_bot_source(self, source):
        """Принимает .py-файл, папку или .zip; находит точку входа и грузит."""
        source = os.path.abspath(source)
        self.bot_source = source

        if source.endswith(".py") and os.path.isfile(source):
            bot_dir = os.path.dirname(source)
            entry = source

        elif os.path.isdir(source):
            bot_dir = source
            entry = self._find_entry_point(bot_dir)
            if not entry:
                messagebox.showerror(
                    "Не найдена точка входа",
                    "В папке нет bot.py / main.py / app.py / run.py\n"
                    "и ни один .py-файл в корне не создаёт telebot.TeleBot(...)."
                )
                self.set_status("⚠ Точка входа не найдена", False)
                return

        elif source.lower().endswith(".zip"):
            if self._tmp_dir and os.path.isdir(self._tmp_dir):
                shutil.rmtree(self._tmp_dir, ignore_errors=True)
                self._tmp_dir = None

            try:
                tmp_root = tempfile.mkdtemp(prefix="tg_emulator_")
                with zipfile.ZipFile(source) as z:
                    z.extractall(tmp_root)
            except Exception:
                self.display_system("Не удалось распаковать ZIP:\n" + traceback.format_exc())
                self.set_status("⚠ Ошибка ZIP", False)
                return

            self._tmp_dir = tmp_root
            bot_dir = tmp_root

            # если в архиве всё лежит в одной папке — заходим в неё
            entries = [
                e for e in os.listdir(tmp_root)
                if not e.startswith("__MACOSX") and not e.startswith(".")
            ]
            if len(entries) == 1 and os.path.isdir(os.path.join(tmp_root, entries[0])):
                bot_dir = os.path.join(tmp_root, entries[0])

            entry = self._find_entry_point(bot_dir)
            if not entry:
                messagebox.showerror(
                    "Не найдена точка входа",
                    "В ZIP-архиве нет bot.py / main.py / app.py / run.py\n"
                    "и ни один .py-файл в корне не создаёт telebot.TeleBot(...)."
                )
                self.set_status("⚠ Точка входа не найдена", False)
                return
        else:
            messagebox.showerror("Не поддерживается", "Нужен .py-файл, папка или .zip-архив.")
            return

        desc = os.path.basename(source.rstrip(os.sep)) or source
        self._load_bot(entry, bot_dir, desc)

    @staticmethod
    def _find_entry_point(directory):
        """Ищет главный файл бота в папке."""
        for name in ("bot.py", "main.py", "app.py", "run.py"):
            p = os.path.join(directory, name)
            if os.path.isfile(p):
                return p

        for name in sorted(os.listdir(directory)):
            if not name.endswith(".py") or name.startswith("_"):
                continue
            p = os.path.join(directory, name)
            try:
                with open(p, "r", encoding="utf-8", errors="ignore") as f:
                    src = f.read()
            except Exception:
                continue
            if "TeleBot(" in src:
                return p

        return None

    def _purge_bot_modules(self, current_dir):
        """Вычищает из sys.modules модули, загруженные из папки бота."""
        for name in list(self._entry_names):
            sys.modules.pop(name, None)
        self._entry_names.clear()

        dirs = set()
        if self._bot_dir:
            dirs.add(os.path.abspath(self._bot_dir))
        if current_dir:
            dirs.add(os.path.abspath(current_dir))
        if not dirs:
            return

        to_del = []
        for name, mod in list(sys.modules.items()):
            f = getattr(mod, "__file__", None)
            if not f:
                continue
            try:
                af = os.path.abspath(f)
            except Exception:
                continue
            for d in dirs:
                if af == d or af.startswith(d + os.sep):
                    to_del.append(name)
                    break

        for name in to_del:
            sys.modules.pop(name, None)

    def _load_bot(self, entry_path, bot_dir, desc):
        _install_fake_telebot()
        TeleBot.instances = []
        self.bot = None

        self.clear_chat()

        # соседние модули бота (import handlers и т.п.) должны находиться
        if self._bot_dir and self._bot_dir in sys.path:
            try:
                sys.path.remove(self._bot_dir)
            except ValueError:
                pass
        if bot_dir not in sys.path:
            sys.path.insert(0, bot_dir)

        # свежий код при перезагрузке
        self._purge_bot_modules(bot_dir)
        self._bot_dir = bot_dir

        # "работаем из папки бота": .env, data.json и т.п. находятся
        try:
            os.chdir(bot_dir)
        except Exception:
            pass

        module_name = "user_bot_" + str(int(time.time()))
        spec = importlib.util.spec_from_file_location(
            module_name,
            entry_path,
            submodule_search_locations=[bot_dir]
        )
        module = importlib.util.module_from_spec(spec)
        sys.modules[module_name] = module
        self._entry_names.append(module_name)

        try:
            with _fake_secrets_env():
                spec.loader.exec_module(module)
        except SystemExit:
            pass
        except Exception:
            self.display_system("Ошибка при загрузке бота:\n" + traceback.format_exc())
            self.set_status("⚠ Ошибка загрузки", False)
            return

        bot = None
        for val in vars(module).values():
            if isinstance(val, TeleBot):
                bot = val
                break

        if bot is None and TeleBot.instances:
            bot = TeleBot.instances[-1]

        if bot is None:
            messagebox.showerror(
                "Не найден TeleBot",
                f"В файле {os.path.basename(entry_path)} не найден объект telebot.TeleBot(...).\n"
                "Убедитесь, что бот использует библиотеку pyTelegramBotAPI (import telebot)."
            )
            self.set_status("⚠ TeleBot не найден", False)
            return

        self.bot = bot
        self.bot.gui = self

        self.set_status(f"✓ {os.path.basename(entry_path)} ({desc})", True)
        self.display_system(
            f"Бот загружен ({len(bot.message_handlers)} текстовых обработчиков, "
            f"{len(bot.callback_query_handlers)} callback-обработчиков)"
        )

        # автоматически отправляем /start после загрузки
        self.root.after(AUTOSTART_DELAY_MS, self._auto_start)

    def _auto_start(self):
        if self.bot:
            self.send_command("/start")

    def register_bot(self, bot):
        pass

    # ---------------- отправка от пользователя ----------------

    def send_start(self):
        self.send_command("/start")

    def on_send(self):
        text = self.entry.get().strip()
        if not text:
            return

        self.entry.delete(0, tk.END)

        if not self.bot:
            self.display_system("Сначала загрузите бота")
            return

        self.send_command(text)

    def send_command(self, text):
        if not self.bot:
            self.display_system("Сначала загрузите бота")
            return

        self.display_incoming(text)
        self.entry.focus_set()
        self._scroll_chat_end()
        threading.Thread(target=self._handle_incoming, args=(text,), daemon=True).start()

    def _handle_incoming(self, text):
        chat = Chat(self.chat_id, first_name=self.user.first_name, username=self.user.username)
        msg = Message(text, chat, self.user, content_type="text")

        try:
            nxt = self.bot._next_step_handlers.pop(self.chat_id, None)
            if nxt:
                cb, args, kwargs = nxt
                cb(msg, *args, **kwargs)
                return

            handled = self.bot.dispatch_message(msg)
            if not handled:
                self.display_system("(нет обработчика для этого сообщения)")
        except Exception:
            self.display_system("Ошибка в обработчике бота:\n" + traceback.format_exc())

    def _on_keyboard_button(self, text, callback_data):
        self.display_incoming(text if callback_data is None else f"[нажато] {text}")
        self._scroll_chat_end()

        if callback_data is None:
            threading.Thread(target=self._handle_incoming, args=(text,), daemon=True).start()
            return

        threading.Thread(target=self._handle_callback, args=(callback_data,), daemon=True).start()

    def _handle_callback(self, data):
        chat = Chat(self.chat_id, first_name=self.user.first_name, username=self.user.username)
        fake_msg = Message(getattr(self, "last_bot_text", ""), chat, User(0, "Бот", "bot", True))
        cq = CallbackQuery(data, fake_msg, self.user)

        try:
            handled = self.bot.dispatch_callback(cq)
            if not handled:
                self.display_system("(нет обработчика для этого callback_data)")
        except Exception:
            self.display_system("Ошибка в callback-обработчике:\n" + traceback.format_exc())

    # ---------------- вывод в чат ----------------

    def display_incoming(self, text):
        self.root.after(0, self._append_message, "user", text)

    def display_outgoing(self, text, reply_markup=None):
        self.last_bot_text = text or ""
        self.root.after(0, self._append_message, "bot", text)

        if isinstance(reply_markup, InlineKeyboardMarkup) and self._markup_has_buttons(reply_markup):
            self.root.after(0, self._append_inline_buttons, reply_markup)
        else:
            self.root.after(0, self.set_keyboard, reply_markup)

    def display_outgoing_photo(self, data, caption=None, reply_markup=None):
        self.last_bot_text = caption or "[фото]"
        self.root.after(0, self._append_photo, data, caption)

        if isinstance(reply_markup, InlineKeyboardMarkup) and self._markup_has_buttons(reply_markup):
            self.root.after(0, self._append_inline_buttons, reply_markup)
        else:
            self.root.after(0, self.set_keyboard, reply_markup)

    def display_system(self, text):
        self.root.after(0, self._append_message, "sys", text)

    def _append_message(self, kind, text):
        if text is None:
            text = ""

        text = str(text)
        text = text.replace("\x00", "")

        if kind == "sys":
            self.chat_area.insert("end", f"— {text} —\n", "sys")
        else:
            bubble_tag = "bot" if kind == "bot" else "user"
            self._insert_rich(text, bubble_tag)

        self.chat_area.see("end")
        self._scroll_chat_end()

    def _insert_rich(self, text, bubble_tag):
        if text == "":
            self.chat_area.insert("end", "\n", (bubble_tag,))
            return

        pos = 0
        for m in COMMAND_RE.finditer(text):
            if m.start() > pos:
                self.chat_area.insert("end", text[pos:m.start()], (bubble_tag,))

            self.chat_area.insert("end", m.group(0), (bubble_tag, "cmd"))
            pos = m.end()

        if pos < len(text):
            self.chat_area.insert("end", text[pos:], (bubble_tag,))

        self.chat_area.insert("end", "\n", (bubble_tag,))

    def _append_photo(self, data, caption):
        start = self.chat_area.index("end-1c")

        if data and _PIL_OK:
            try:
                img = Image.open(io.BytesIO(data))
                img.thumbnail((260, 260))
                tk_img = ImageTk.PhotoImage(img)
                self._photo_refs.append(tk_img)

                self.chat_area.image_create("end", image=tk_img)
                end = self.chat_area.index("end-1c")
                self.chat_area.tag_add("bot", start, end)
                self.chat_area.insert("end", "\n", ("bot",))
            except Exception:
                self._insert_rich("[не удалось открыть изображение]", "bot")
        elif data and not _PIL_OK:
            self._insert_rich(
                "[фото получено, но для показа картинок нужен пакет Pillow: pip install pillow]",
                "bot"
            )
        else:
            self._insert_rich("[не удалось скачать фото]", "bot")

        if caption:
            self._insert_rich(caption, "bot")

        self.chat_area.see("end")
        self._scroll_chat_end()

    def clear_chat(self):
        self.chat_area.delete("1.0", "end")
        self._photo_refs.clear()
        self._inline_frames.clear()
        self._last_inline_frame = None

        self.active_markup = None
        self.kb_user_hidden = False
        self.force_reply_placeholder = None
        self._build_keyboard_widgets(None)
        self._update_kb_panel()

    # ---------------- inline-кнопки в чате (как в Telegram) ----------------

    def _fill_inline_frame(self, container, markup):
        p = self.p

        for w in container.winfo_children():
            w.destroy()

        for row in markup.rows:
            if not row:
                continue

            row_frame = tk.Frame(container, bg=p["chat_bg"])
            row_frame.pack(fill="x", pady=2)

            for item in row:
                text = getattr(item, "text", str(item))
                cb = getattr(item, "callback_data", None)
                url = getattr(item, "url", None)

                label = text if not url else f"{text} 🔗"

                btn = tk.Button(
                    row_frame,
                    text=label,
                    command=lambda t=text, d=cb, u=url: self._inline_click(t, d, u),
                    bg=p["inline_btn"],
                    fg=p["link"],
                    activebackground=p["inline_active"],
                    activeforeground=p["link"],
                    relief="flat",
                    bd=0,
                    cursor="hand2",
                    font=(self.base_font_name, 9),
                    padx=6,
                    pady=4
                )
                btn.pack(side="left", fill="x", expand=True, padx=2, pady=1)

    def _restyle_inline_frame(self, outer):
        p = self.p
        try:
            outer.config(bg=p["chat_bg"])
            for row_frame in outer.winfo_children():
                row_frame.config(bg=p["chat_bg"])
                for btn in row_frame.winfo_children():
                    btn.config(
                        bg=p["inline_btn"],
                        fg=p["link"],
                        activebackground=p["inline_active"],
                        activeforeground=p["link"]
                    )
        except Exception:
            pass

    def _append_inline_buttons(self, markup):
        p = self.p

        outer = tk.Frame(self.chat_area, bg=p["chat_bg"], bd=0, highlightthickness=0)
        self._fill_inline_frame(outer, markup)

        start = self.chat_area.index("end-1c")
        self.chat_area.window_create("end", window=outer)
        end = self.chat_area.index("end-1c")
        self.chat_area.tag_add("inline", start, end)
        self.chat_area.insert("end", "\n", ("inline",))

        self._inline_frames.append(outer)
        self._last_inline_frame = outer

        self.chat_area.see("end")
        self._scroll_chat_end()

    def edit_reply_markup(self, markup):
        if isinstance(markup, InlineKeyboardMarkup):
            outer = self._last_inline_frame
            if outer is not None and outer.winfo_exists() and self._markup_has_buttons(markup):
                self.root.after(0, self._fill_inline_frame, outer, markup)
                self.root.after(0, self._scroll_chat_end)
            return

        self.root.after(0, self.set_keyboard, markup)

    # ---------------- команды-ссылки ----------------

    def _command_at_index(self, index):
        try:
            line_start = self.chat_area.index(f"{index} linestart")
            line_end = self.chat_area.index(f"{index} lineend")
            line = self.chat_area.get(line_start, line_end)

            col = int(self.chat_area.index(index).split(".")[1])
            if col > len(line):
                col = len(line)

            for m in COMMAND_RE.finditer(line):
                if m.start() <= col < m.end():
                    return m.group(0)
        except Exception:
            pass

        return None

    def _on_chat_button1(self, event):
        index = self.chat_area.index(f"@{event.x},{event.y}")
        cmd = self._command_at_index(index)
        if cmd:
            self.send_command(cmd)
            return "break"
        return None

    def _on_chat_motion(self, event):
        index = self.chat_area.index(f"@{event.x},{event.y}")
        if self._command_at_index(index):
            self.chat_area.config(cursor="hand2")
        else:
            self.chat_area.config(cursor="arrow")

    # ---------------- главное меню (reply-клавиатура) ----------------

    @staticmethod
    def _markup_has_buttons(markup):
        rows = getattr(markup, "rows", None)
        if not rows:
            return False
        for row in rows:
            if row:
                return True
        return False

    def _keyboard_has_buttons(self):
        return self._markup_has_buttons(self.active_markup)

    def set_keyboard(self, markup):
        if markup is None:
            self._update_kb_panel()
            return

        if isinstance(markup, ReplyKeyboardRemove):
            if self._keyboard_has_buttons():
                self.kb_user_hidden = True
            self._update_kb_panel()
            return

        if isinstance(markup, ForceReply):
            self.force_reply_placeholder = markup.input_field_placeholder or "введите ответ"
            self._update_kb_panel()
            return

        if isinstance(markup, InlineKeyboardMarkup):
            self._update_kb_panel()
            return

        if not self._markup_has_buttons(markup):
            self._update_kb_panel()
            return

        self.active_markup = markup
        self.kb_user_hidden = False
        self.force_reply_placeholder = None
        self._build_keyboard_widgets(markup)
        self._update_kb_panel()

    def _build_keyboard_widgets(self, markup):
        for w in self.kb_frame.winfo_children():
            w.destroy()

        if not self._markup_has_buttons(markup):
            self._update_kb_canvas()
            return

        for row in markup.rows:
            if not row:
                continue

            row_frame = tk.Frame(self.kb_frame, bg=self.p["keyboard_bg"])
            row_frame.pack(fill="x", pady=2)
            self._bind_wheel(row_frame)

            for item in row:
                text = getattr(item, "text", str(item))
                btn = self._mkbutton(
                    row_frame,
                    text,
                    lambda t=text: self._on_keyboard_button(t, None),
                    small=True,
                    track=False
                )
                btn.pack(side="left", fill="x", expand=True, padx=3, pady=2)
                self._bind_wheel(btn)

        self.kb_frame.update_idletasks()
        self._update_kb_canvas()

    def _update_kb_panel(self):
        has_buttons = self._keyboard_has_buttons()

        if has_buttons:
            self.menu_btn.config(state="normal")

            if self.kb_user_hidden:
                self.kb_container.grid_remove()
                self.kb_separator.grid_remove()
                self.menu_btn.config(text="☰")
            else:
                self.kb_separator.grid()
                self.kb_container.grid()
                self.menu_btn.config(text="✕")
        else:
            self.menu_btn.config(state="disabled", text="☰")
            self.kb_container.grid_remove()
            self.kb_separator.grid_remove()

        if self.force_reply_placeholder:
            self.hint_lbl.config(text=f"💬 Бот ждёт текстовый ответ ({self.force_reply_placeholder})")
            self.hint_lbl.grid()
            self.entry.focus_set()
        else:
            self.hint_lbl.config(text="")
            self.hint_lbl.grid_remove()

        self._update_kb_canvas()
        self.root.after(0, self._ensure_min_window_size)
        self._scroll_chat_end()

    def toggle_menu(self):
        if not self._keyboard_has_buttons():
            return

        self.kb_user_hidden = not self.kb_user_hidden
        self._update_kb_panel()

    def _inline_click(self, text, callback_data, url):
        if url:
            self.display_system(f"(ссылка, откройте вручную) {url}")
            return

        self._on_keyboard_button(text, callback_data)

    def _update_kb_canvas(self):
        bbox = self.kb_canvas.bbox("all")
        if bbox:
            self.kb_canvas.configure(scrollregion=bbox)
        else:
            self.kb_canvas.configure(scrollregion=(0, 0, 0, 0))

        needed = self.kb_frame.winfo_reqheight()
        max_h = 180

        shown_h = 0 if needed <= 1 else min(needed, max_h)
        self.kb_canvas.configure(height=shown_h)

        if needed > max_h:
            if not self._kb_scroll_visible:
                self.kb_scroll.pack(side="right", fill="y")
                self._kb_scroll_visible = True
        else:
            if self._kb_scroll_visible:
                self.kb_scroll.pack_forget()
                self._kb_scroll_visible = False

        self.root.after(0, self._ensure_min_window_size)

    # ---------------- колесо мыши для панели кнопок ----------------

    def _bind_wheel(self, widget):
        widget.bind("<MouseWheel>", self._kb_wheel, add="+")
        widget.bind("<Button-4>", self._kb_wheel_linux, add="+")
        widget.bind("<Button-5>", self._kb_wheel_linux, add="+")

    def _kb_wheel(self, event):
        if not self.kb_container.winfo_viewable():
            return

        if self.kb_frame.winfo_reqheight() <= self.kb_canvas.winfo_height():
            return

        if event.delta:
            self.kb_canvas.yview_scroll(-1 * int(event.delta / 120), "units")

        return "break"

    def _kb_wheel_linux(self, event):
        if not self.kb_container.winfo_viewable():
            return

        if self.kb_frame.winfo_reqheight() <= self.kb_canvas.winfo_height():
            return

        if event.num == 4:
            self.kb_canvas.yview_scroll(-1, "units")
        elif event.num == 5:
            self.kb_canvas.yview_scroll(1, "units")

        return "break"

    # ---------------- выделение и копирование ----------------

    def _show_chat_menu(self, event):
        self.chat_area.focus_set()

        if not self.chat_area.tag_ranges("sel"):
            self._select_word_at(event.x, event.y)

        has_selection = bool(self.chat_area.tag_ranges("sel"))
        self.chat_menu.entryconfig(0, state="normal" if has_selection else "disabled")

        self.chat_menu.tk_popup(event.x_root, event.y_root)

    def _select_word_at(self, x, y):
        try:
            index = self.chat_area.index(f"@{x},{y}")
            line_start = self.chat_area.index(f"{index} linestart")
            line_end = self.chat_area.index(f"{index} lineend")
            line = self.chat_area.get(line_start, line_end)

            col = int(self.chat_area.index(index).split(".")[1])
            if col > len(line):
                col = len(line)

            for m in re.finditer(r"[\w/@#.:?=%&~+-]+", line):
                if m.start() <= col <= m.end():
                    start = f"{line_start}+{m.start()}c"
                    end = f"{line_start}+{m.end()}c"

                    self.chat_area.tag_remove("sel", "1.0", "end")
                    self.chat_area.tag_add("sel", start, end)
                    break
        except Exception:
            pass

    def copy_selected(self):
        try:
            if self.chat_area.tag_ranges("sel"):
                text = self.chat_area.get("sel.first", "sel.last")
                self.root.clipboard_clear()
                self.root.clipboard_append(text)
        except Exception:
            pass

    def select_all_chat(self):
        try:
            self.chat_area.tag_remove("sel", "1.0", "end")
            self.chat_area.tag_add("sel", "1.0", "end-1c")
        except Exception:
            pass

    def _on_chat_key(self, event):
        ctrl = bool(event.state & 0x4)
        key = event.keysym.lower()

        if ctrl and key in ("c", "insert"):
            self.copy_selected()
            return "break"

        if ctrl and key == "a":
            self.select_all_chat()
            return "break"

        if ctrl and key in ("v", "x"):
            return "break"

        if key in ("left", "right", "up", "down", "home", "end", "prior", "next"):
            return None

        return "break"

    # ---------------- диалоги ----------------

    def edit_user_dialog(self):
        new_id = simpledialog.askinteger(
            "Chat ID",
            "ID пользователя:",
            initialvalue=self.chat_id
        )
        if new_id is None:
            return

        new_name = simpledialog.askstring(
            "Имя",
            "Имя пользователя:",
            initialvalue=self.user.first_name
        )

        self.chat_id = new_id
        self.user = User(new_id, new_name or "Пользователь", "test_user")

        self.display_system(f"Пользователь: {self.user.first_name} (id={self.chat_id})")


def main():
    root = tk.Tk()
    app = EmulatorGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()