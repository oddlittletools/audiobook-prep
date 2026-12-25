#!/usr/bin/env python3
"""audiobook-prep: find the words an AI narrator is likely to get wrong, before
you make the audio, then check the finished audio against the book.

    python audiobook_prep.py scan book.epub
    python audiobook_prep.py apply book-prep
    python audiobook_prep.py check book-prep/chapters/01-title.txt transcript.srt

Python 3.8 or newer, standard library only. No network. Your book is only read.
"""

import argparse
import bisect
import csv
import difflib
import html
import io
import json
import math
import os
import posixpath
import re
import sys
import unicodedata
import zipfile
from collections import Counter, OrderedDict
from html.parser import HTMLParser
from urllib.parse import unquote
from xml.etree import ElementTree

__version__ = "0.1.0"

# A word: letters or digits, with inner apostrophes and hyphens.
WORD_RE = re.compile(r"[^\W_]+(?:['\u2019\-][^\W_]+)*")
UPPER_ROMAN = re.compile(r"^(?=[IVXLC])(?:XC|XL|L?X{0,3})(?:IX|IV|V?I{0,3})$|^C{1,3}(?:XC|XL|L?X{0,3})(?:IX|IV|V?I{0,3})$")


class PrepError(Exception):
    """A problem the user can act on."""


def plural(n, word, more=None):
    return "%d %s" % (n, word if n == 1 else (more or word + "s"))


# --------------------------------------------------------------------------
# Reading books. Every reader returns a list of blocks: (kind, level, text),
# kind "h" (heading) or "p" (paragraph). Italics are kept as _underscores_.
# --------------------------------------------------------------------------

def decode_bytes(data):
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        return data.decode("utf-16")
    try:
        return data.decode("utf-8-sig")
    except UnicodeDecodeError:
        return data.decode("cp1252", errors="replace")


def read_file_text(path):
    with open(path, "rb") as f:
        return decode_bytes(f.read()).replace("\r\n", "\n").replace("\r", "\n")


GUTENBERG_START = re.compile(r"^\s*\*\*\*\s*START OF TH.*?\*\*\*\s*$", re.M | re.I)
GUTENBERG_END = re.compile(r"^\s*(?:\*\*\*\s*END OF TH|End of (?:the )?Project Gutenberg)", re.M | re.I)


def strip_gutenberg(text):
    m = GUTENBERG_START.search(text)
    if m:
        text = text[m.end():]
    m = GUTENBERG_END.search(text)
    if m:
        text = text[:m.start()]
    return text


PAGE_NUMBER_LINE = re.compile(
    r"^\s*(?:[-\u2013\u2014\[\(\{|]\s*)?(?:(?:page|pg|p\.)\s*)?\d{1,4}(?:\s*(?:of|/)\s*\d{1,4})?(?:\s*[-\u2013\u2014\]\)\}|])?\s*$", re.I)


def remove_page_furniture(text):
    """Remove page number lines and running headers from plain text."""
    lines = text.replace("\f", "\n\f\n").split("\n")
    drop = set()
    for i, line in enumerate(lines):
        if line == "\f":
            drop.add(i)
        elif PAGE_NUMBER_LINE.match(line):
            drop.add(i)

    def key(line):
        return re.sub(r"\d+|\b[ivxl]+\b", "", line.strip().lower()).strip(" -|\t")

    near_page = set()
    for i in drop:
        for step in (-1, 1):
            j = i + step
            while 0 <= j < len(lines) and not lines[j].strip():
                j += step
            if 0 <= j < len(lines):
                near_page.add(j)
    candidates = {}
    for i, line in enumerate(lines):
        s = line.strip()
        if not s or len(s) > 60 or s[-1] in ".!?,;:\"'\u201d\u2019" or i in drop:
            continue
        k = key(s)
        if k:
            candidates.setdefault(k, []).append(i)
    for k, rows in candidates.items():
        if len(rows) < 4:
            continue
        numbered = sum(1 for i in rows if re.match(r"^\s*\d{1,4}\s{2,}|.*\s{2,}\d{1,4}\s*$", lines[i]))
        beside = sum(1 for i in rows if i in near_page)
        if numbered * 2 >= len(rows) or beside * 2 >= len(rows):
            drop.update(rows)
    # A page break in the middle of a paragraph leaves blank lines around the
    # removed lines. Close that gap when the sentence clearly goes on.
    out = []
    removed_since_text = False
    for i, line in enumerate(lines):
        if i in drop:
            removed_since_text = True
            continue
        if line.strip():
            if removed_since_text:
                last = len(out) - 1
                while last >= 0 and not out[last].strip():
                    last -= 1
                if last >= 0 and (line.lstrip()[:1].islower() or out[last].rstrip().endswith("-")):
                    del out[last + 1:]
            removed_since_text = False
        out.append(line)
    return "\n".join(out)


HEADING_WORD = re.compile(
    r"^(?:chapter|book|part|stave|letter|act|scene|canto|section|volume)\s+(?:[ivxlc\d]+|one|two|three|four|five|six|seven|eight|nine|ten|eleven|twelve|the\s+\w+)\b", re.I)
HEADING_SOLO = re.compile(r"^(?:preface|prologue|epilogue|introduction|foreword|afterword|appendix|contents|table of contents|dedication|conclusion)\.?$", re.I)
SCENE_BREAK = re.compile(r"^(?:\s*[*\u2022\u00b7~#\-=_+\u2042\u2766\u2767\u25c6\u25ca]\s*){1,}$|^\s*(?:\.\s*){3,}$|^\s*(?:o\s*){3}O?(?:\s*o)*\s*$")
LONE_PUNCT = re.compile(r"^[^\w]+$")


def heading_level(lines, strong_gap):
    """Return 1 or 2 when a plain text block looks like a heading, else 0."""
    if len(lines) > 3:
        return 0
    text = " ".join(x.strip() for x in lines).strip().strip("_")
    if not text or len(text) > 90 or LONE_PUNCT.match(text):
        return 0
    if HEADING_WORD.match(text) and (len(text) < 70 or len(lines) <= 2):
        return 1
    if HEADING_SOLO.match(text):
        return 1
    if text[-1] in ",;:\"'\u201d\u2019!?":
        return 0
    words = text.split()
    if strong_gap and len(lines) == 1 and re.match(r"^(?:[IVX]{1,7}|X[IVXL]{0,5})$", text):
        return 1
    letters = [c for c in text if c.isalpha()]
    caps = len(letters) > 1 and all(c.isupper() for c in letters)
    if re.match(r"^[IVXLC]{1,7}\.(?:\s+\S.*)?$", text) and (strong_gap or caps) and len(words) <= 12:
        return 1
    if caps and len(words) <= 10 and strong_gap:
        return 2
    return 0


def blocks_from_text(text, markdown=False):
    text = strip_gutenberg(text)
    if not markdown:
        text = remove_page_furniture(text)
    text = re.sub(r"[ \t]+\n", "\n", text)
    # Border lines of tables drawn with characters.
    text = re.sub(r"(?m)^[ \t]*[+|][ \t+\-=|:]*[+|]$\n?", "", text)
    blocks = []
    in_code = False
    parts = re.split(r"(\n[ \t]*\n(?:[ \t]*\n)*)", text.strip("\n"))
    # Files without blank lines: every long line is its own paragraph.
    if len(parts) == 1 and parts[0].count("\n") > 5:
        lines = parts[0].split("\n")
        if sum(len(x) for x in lines) / len(lines) > 120:
            parts = []
            for line in lines:
                parts += [line, "\n\n"]
    gap = 3
    for index, part in enumerate(parts):
        if index % 2:
            gap = part.count("\n")
            continue
        lines = [x for x in part.split("\n") if x.strip()]
        if markdown:
            kept = []
            for line in lines:
                if line.lstrip().startswith("```"):
                    in_code = not in_code
                    continue
                if in_code:
                    continue
                m = re.match(r"^\s*(#{1,6})\s+(.*?)\s*#*$", line)
                if m:
                    if kept:
                        blocks.append(("p", 0, markdown_inline(join_lines(kept))))
                        kept = []
                    blocks.append(("h", min(len(m.group(1)), 2), markdown_inline(m.group(2))))
                    continue
                if SCENE_BREAK.match(line):
                    kept.append(line)
                    continue
                kept.append(re.sub(r"^\s*(?:>\s?|[-*+]\s+)", "", line))
            if kept:
                blocks.append(("p", 0, markdown_inline(join_lines(kept))))
            continue
        if not lines:
            continue
        if all(SCENE_BREAK.match(x) for x in lines):
            blocks.append(("p", 0, " ".join(x.strip() for x in lines)))
            continue
        level = heading_level(lines, gap >= 2 or index == 0)
        # "CHAPTER I." on one line and the title on the next belong together.
        if not level and len(lines) > 1 and HEADING_WORD.match(lines[0].strip()) and len(lines[0].strip()) < 20:
            if len(lines) <= 3 and len(" ".join(lines)) < 90:
                level = 1
            else:
                blocks.append(("h", 1, lines[0].strip()))
                lines = lines[1:]
        joined = join_lines(lines)
        blocks.append(("h" if level else "p", level, joined))
    return blocks


def markdown_inline(text):
    text = re.sub(r"!\[[^\]]*\]\([^)]*\)", "", text)
    text = re.sub(r"\[\^[^\]]+\]:?", "", text)
    text = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"(\*\*|__)(?=\S)(.+?)(?<=\S)\1", r"\2", text)
    text = re.sub(r"(?<![\w*])\*(?=\S)([^*]+?)(?<=\S)\*(?![\w*])", r"_\1_", text)
    text = re.sub(r"`([^`]*)`", r"\1", text)
    return re.sub(r"<[^>]{1,80}>", "", text)


def join_lines(lines):
    """Join hard wrapped lines. A hyphen at a line end is marked for later."""
    out = ""
    for line in lines:
        line = line.strip()
        if not out:
            out = line
        elif re.search(r"[^\W\d_]\u00ad$", out):
            out = out[:-1] + line
        elif re.search(r"[^\W\d_]-$", out) and line[:1].islower():
            out = out + "\x01" + line
        else:
            out = out + " " + line
    return out


class BookHTML(HTMLParser):
    BLOCK = {"p", "div", "li", "blockquote", "tr", "section", "article", "body", "br", "hr",
             "h1", "h2", "h3", "h4", "h5", "h6", "pre", "table", "ul", "ol", "dt", "dd", "figcaption"}
    VOID = {"br", "hr", "img", "meta", "link", "input", "source", "col", "area", "base", "wbr"}
    SKIP_CLASS = re.compile(r"pg-boilerplate|pgheader|page-?num|pagebreak|footnote|noteref|running-?head|\btoc\b", re.I)

    def __init__(self):
        HTMLParser.__init__(self, convert_charrefs=True)
        self.blocks = []
        self.buf = []
        self.level = 0
        self.stack = []  # (tag, skipping)
        self.skipping = 0
        self.pre = False

    def flush(self):
        text = "".join(self.buf)
        self.buf = []
        if self.pre:
            text = join_lines([x for x in text.split("\n") if x.strip()])
        text = re.sub(r"[ \t\r\n\f]+", " ", text).strip()
        text = re.sub(r"_(\s*)_", r"\1", text)
        if text:
            self.blocks.append(("h" if self.level else "p", self.level, text))

    def handle_starttag(self, tag, attrs):
        a = dict((k, v or "") for k, v in attrs)
        if tag in self.VOID:
            if tag == "br":
                self.buf.append(" ")
            elif tag == "hr" and not self.skipping:
                self.flush()
            return
        kind = a.get("epub:type", "") + " " + a.get("role", "")
        mark = " ".join((a.get("class", ""), a.get("id", "")))
        skip = (tag in ("script", "style", "head", "nav", "rt", "rp", "svg", "math")
                or re.search(r"toc|noteref|footnote|pagebreak|endnote", kind) is not None
                or (tag != "body" and self.SKIP_CLASS.search(mark) is not None))
        if tag == "sup" and not skip:
            skip = True
            self.stack.append(("sup-keep", False))
            self.skipping += 1
            self.sup_start = len(self.buf)
            return
        if tag in self.BLOCK and not self.skipping:
            self.flush()
            if re.match(r"h[1-6]$", tag):
                self.level = 1 if tag in ("h1", "h2") else 2
            if tag == "pre":
                self.pre = True
        if tag in ("i", "em", "cite") and not self.skipping:
            self.buf.append("_")
        self.stack.append((tag, skip))
        if skip:
            self.skipping += 1

    def handle_endtag(self, tag):
        if tag in self.VOID:
            return
        if tag == "sup" and self.stack and self.stack[-1][0] == "sup-keep":
            self.stack.pop()
            self.skipping -= 1
            inner = "".join(self.buf[self.sup_start:]).strip()
            del self.buf[self.sup_start:]
            # Keep ordinals such as 1<sup>st</sup>, drop footnote markers.
            if not self.skipping and re.match(r"^(?:st|nd|rd|th|er|re|e|r|me|lle)$", inner):
                self.buf.append(inner)
            return
        if not any(t == tag for t, _ in self.stack):
            return
        while self.stack:
            t, skip = self.stack.pop()
            if skip:
                self.skipping -= 1
            if t == tag:
                break
        if tag in ("i", "em", "cite") and not self.skipping:
            self.buf.append("_")
        if tag in self.BLOCK and not self.skipping:
            self.flush()
            self.level = 0
            if tag == "pre":
                self.pre = False

    def handle_data(self, data):
        if not self.skipping or (self.stack and self.stack[-1][0] == "sup-keep" and self.skipping == 1):
            self.buf.append(data)


MAX_MEMBER = 40 * 1000 * 1000


def zip_read(z, name):
    if z.getinfo(name).file_size > MAX_MEMBER:
        raise PrepError("A file inside the book is larger than 40 MB: %s" % name)
    return z.read(name)


def blocks_from_epub(path):
    with zipfile.ZipFile(path) as z:
        names = set(z.namelist())
        if "META-INF/encryption.xml" in names:
            enc = decode_bytes(zip_read(z, "META-INF/encryption.xml"))
            if re.search(r"xmlenc#aes|adept|fairplay", enc, re.I):
                raise PrepError("This EPUB is copy protected (DRM). Its text cannot be read.")
        container = ElementTree.fromstring(zip_read(z, "META-INF/container.xml"))
        opf = next(e.get("full-path") for e in container.iter() if e.tag.endswith("rootfile"))
        root = ElementTree.fromstring(zip_read(z, opf))
        base = posixpath.dirname(opf)
        manifest = {}
        for e in root.iter():
            if e.tag.endswith("}item") or e.tag == "item":
                manifest[e.get("id")] = (e.get("href"), e.get("media-type", ""), e.get("properties", ""))
        blocks = []
        for e in root.iter():
            if not (e.tag.endswith("}itemref") or e.tag == "itemref"):
                continue
            href, media, props = manifest.get(e.get("idref"), ("", "", ""))
            if "html" not in media or "nav" in props.split():
                continue
            if re.search(r"(?:^|/)(?:nav|toc|cover|wrap0000)[^/]*$", href, re.I):
                continue
            name = posixpath.normpath(posixpath.join(base, unquote(href.split("#")[0])))
            if name not in names:
                continue
            parser = BookHTML()
            parser.feed(decode_bytes(zip_read(z, name)))
            parser.close()
            parser.flush()
            blocks.extend(parser.blocks)
    # Project Gutenberg start and end markers inside the HTML.
    for i, b in enumerate(blocks):
        if re.search(r"\*\*\* ?START OF TH", b[2]):
            blocks = blocks[i + 1:]
            break
    for i, b in enumerate(blocks):
        if re.search(r"\*\*\* ?END OF TH|^End of (?:the )?Project Gutenberg", b[2]):
            blocks = blocks[:i]
            break
    return blocks


W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"


def blocks_from_docx(path):
    with zipfile.ZipFile(path) as z:
        root = ElementTree.fromstring(zip_read(z, "word/document.xml"))
    blocks = []
    for p in root.iter(W + "p"):
        style = p.find(W + "pPr/" + W + "pStyle")
        style = style.get(W + "val", "") if style is not None else ""
        parts = []
        for run in p.iter(W + "r"):
            props = run.find(W + "rPr")
            italic = False
            if props is not None:
                if props.find(W + "vertAlign") is not None and props.find(W + "vertAlign").get(W + "val") == "superscript":
                    if not re.match(r"^(?:st|nd|rd|th)$", "".join(t.text or "" for t in run.findall(W + "t"))):
                        continue
                i = props.find(W + "i")
                italic = i is not None and i.get(W + "val", "true") not in ("0", "false")
            text = ""
            for child in run:
                if child.tag == W + "t":
                    text += child.text or ""
                elif child.tag in (W + "tab", W + "br", W + "cr"):
                    text += " "
                elif child.tag == W + "noBreakHyphen":
                    text += "-"
            if italic and text.strip():
                text = "_" + text + "_"
            parts.append(text)
        text = re.sub(r"_(\s*)_", r"\1", "".join(parts))
        text = re.sub(r"\s+", " ", text).strip()
        if not text or re.match(r"(?i)^toc", style):
            continue
        m = re.match(r"(?i)^(?:heading|berschrift|titre|title)\D*(\d?)", style)
        if m:
            blocks.append(("h", 2 if m.group(1) not in ("", "1", "2") else 1, text))
        else:
            level = 1 if HEADING_WORD.match(text) and len(text) < 60 else 0
            blocks.append(("h" if level else "p", level, text))
    return blocks


def read_blocks(path):
    ext = os.path.splitext(path)[1].lower()
    if not os.path.isfile(path):
        raise PrepError("File not found: %s" % path)
    try:
        if ext == ".epub":
            return blocks_from_epub(path)
        if ext == ".docx":
            return blocks_from_docx(path)
    except (zipfile.BadZipFile, KeyError, StopIteration, ElementTree.ParseError) as e:
        raise PrepError("Cannot read %s: %s" % (os.path.basename(path), e))
    if ext in (".txt", ".md", ".markdown", ""):
        return blocks_from_text(read_file_text(path), markdown=ext in (".md", ".markdown"))
    raise PrepError("Unknown file type %s. Use .epub, .docx, .txt or .md." % ext)


# --------------------------------------------------------------------------
# Cleaning and chapters
# --------------------------------------------------------------------------

SUPERSCRIPTS = "\u00b9\u00b2\u00b3\u2070\u2074\u2075\u2076\u2077\u2078\u2079"


def clean_text(text):
    text = text.replace("\u00ad", "").replace("\u200b", "").replace("\ufeff", "")
    text = re.sub(r"[\u00a0\u2009\u202f]", " ", text)
    text = unicodedata.normalize("NFC", text)
    text = re.sub(r"\^\{([^{}]{1,6})\}", r"\1", text)
    text = re.sub(r"\[(?:illustration|sidenote|image)[^\[\]]*(?:\[[^\]]*\][^\[\]]*)*\]", "", text, flags=re.I)
    text = re.sub(r"\[(?:pg\.?|page)\s*[\divxlc]+\]|\{\s*(?:pg\.?\s*)?\d{1,4}\s*\}", "", text, flags=re.I)
    text = re.sub(r"\[\s*(?:\d{1,3}|\*|[a-z])\s*\]", "", text)
    text = re.sub("(?<=[^\\W\\d_][^\\W\\d_])[%s]+|(?<=[.,;:!?\"\u201d\u2019])[%s]+" % (SUPERSCRIPTS, SUPERSCRIPTS), "", text)
    # Footnote digits glued to punctuation after a word: "said.12 Then"
    text = re.sub(r"(?<=[a-z][a-z][.,;:\"\u201d])\d{1,2}(?=\s|$)", "", text)
    text = re.sub(r"(?<=[a-z][a-z])[*\u2020\u2021]+(?=[\s.,;:]|$)", "", text)
    text = re.sub(r"[ \t]{2,}", " ", text)
    return text.strip()


def resolve_hyphens(blocks):
    """Decide for every line end hyphen whether it is part of the word."""
    words = Counter()
    for _, _, t in blocks:
        for w in WORD_RE.findall(t.replace("\x01", "- ")):
            words[w.lower()] += 1
    out = []
    pattern = re.compile(r"([^\W\d_]+(?:['\u2019\-][^\W\d_]+)*)-\x01([^\W\d_]+)")

    def choose(m):
        left, right = m.group(1), m.group(2)
        joined, hyphened = (left + right).lower(), (left + "-" + right).lower()
        if words[hyphened] > words[joined]:
            return left + "-" + right
        if words[joined]:
            return left + right
        tail = left.split("-")[-1].lower()
        if words[tail] > 1 and words[right.lower()] > 1:
            return left + "-" + right
        return left + right

    for kind, level, t in blocks:
        t = pattern.sub(choose, t).replace("\x01", "")
        out.append((kind, level, t))
    return out


# Notes added by the people who made the ebook, not part of the book.
EBOOK_NOTE = re.compile(r"(?i)illustrated edition of this title|^(?:e-?text )?(?:produced|prepared) by |^transcriber['\u2019]?s?['\u2019]? notes?\b")
NUMBERED_HEADING = re.compile(r"(?i)^(?:chapter|adventure|part|book|stave|letter|[ivxl]{1,7}(?:\.|$))")


def split_chapters(blocks):
    """Return [{"title": str, "paras": [str]}]. The title is read aloud too."""
    chapters = [{"title": "", "paras": [], "headings": 0}]
    skipping_contents = False
    contents_skipped = False
    listed, pending = set(), ""

    def heading(chapter_text):
        current = chapters[-1]
        if current["paras"] and len(current["paras"]) == current["headings"]:
            current["paras"].append(chapter_text)
            current["headings"] += 1
            current["title"] = (chapter_text if NUMBERED_HEADING.match(chapter_text)
                                else current["title"] + " " + chapter_text)
        else:
            chapters.append({"title": chapter_text, "paras": [chapter_text], "headings": 1})

    for index, (kind, level, text) in enumerate(blocks):
        text = clean_text(text)
        if not text or (index < 15 and EBOOK_NOTE.search(text)):
            continue
        bare = text.strip("_ .:").lower()
        if bare in ("contents", "table of contents", "illustrations", "list of illustrations"):
            skipping_contents = True
            contents_skipped = True
            continue
        if skipping_contents:
            # A table of contents ends at a heading that was already listed,
            # or at the first real paragraph.
            key = re.sub(r"\W+", "", text.lower())
            if kind == "h" and key in listed:
                skipping_contents = False
            elif kind == "p" and len(text.split()) > 40 and re.search(r"[a-z][.!?]\s", text):
                skipping_contents = False
                if pending:
                    heading(pending)
            else:
                listed.add(key)
                pending = text if kind == "h" else ""
                continue
        if kind == "h" and level == 1:
            heading(text)
        else:
            current = chapters[-1]
            if kind == "h" and current["paras"] and len(current["paras"]) == current["headings"]:
                current["headings"] += 1
                if not re.match(r"^[IVXL]{1,7}\.?$", text):
                    current["title"] += " " + text
            current["paras"].append(text)
    # Title pages and other scraps join the following chapter.
    merged = []
    carry = []
    for c in chapters:
        if not c["paras"]:
            continue
        words = sum(len(p.split()) for p in c["paras"])
        if words < 60 and c is not chapters[-1]:
            carry.extend(c["paras"])
            continue
        if carry:
            c["paras"] = carry + c["paras"]
            carry = []
        merged.append(c)
    if carry:
        merged.append({"title": "", "paras": carry, "headings": 0})
    if not merged:
        raise PrepError("No text was found in this file.")
    for c in merged:
        c["title"] = (c["title"] or ("Front matter" if c is merged[0] and len(merged) > 1 else "Text")).replace("_", "")
    return merged, contents_skipped


def load_book(path):
    blocks = read_blocks(path)
    blocks = resolve_hyphens(blocks)
    return split_chapters(blocks)


def strip_italics(text):
    """Remove _italic_ marks, return (clean text, list of italic strings)."""
    italics = []

    def take(m):
        italics.append(m.group(1))
        return m.group(1)

    text = re.sub(r"(?<![^\W_])_(?!\s)([^_]{1,400}?)(?<!\s)_(?![^\W_])", take, text)
    return text.replace("_", ""), italics


# --------------------------------------------------------------------------
# Sentences
# --------------------------------------------------------------------------

ABBREV_NEVER_END = {"mr", "mrs", "ms", "messrs", "dr", "st", "mt", "prof", "rev", "hon", "capt", "col",
                    "gen", "lt", "sgt", "mme", "mlle", "m", "fr", "gov", "sen", "maj", "cf", "vs", "viz", "e.g", "i.e"}
ABBREV_BEFORE_NUMBER = {"no", "nos", "vol", "fig", "p", "pp", "ch", "sec", "art"}
SENTENCE_END = re.compile(r"[.!?\u2026]+[\"'\u201d\u2019)\]]*(?=\s+[\"'\u201c\u2018(\[]*[A-Z0-9\u00c0-\u00de])")


def split_sentences(text):
    """Return (start, end) spans of the sentences in a paragraph."""
    spans = []
    start = 0
    for m in SENTENCE_END.finditer(text):
        if m.group(0)[0] == ".":
            head = text[max(0, m.start() - 20):m.start()]
            token = re.search(r"([A-Za-z](?:[A-Za-z.]*[A-Za-z])?)$", head)
            if token:
                t = token.group(1)
                low = t.lower()
                if low in ABBREV_NEVER_END:
                    continue
                if low in ABBREV_BEFORE_NUMBER and re.match(r"\s+\d", text[m.end():m.end() + 8]):
                    continue
                if len(t) == 1 and t.isupper():
                    before = head[:token.start()].rstrip()
                    # "J. K. Smith" is one sentence, "you and I. Then" is two.
                    if t != "I" or not before or before[-1] in ".,;:" or before.split()[-1][:1].isupper():
                        continue
        spans.append((start, m.end()))
        start = m.end()
        while start < len(text) and text[start].isspace():
            start += 1
    if start < len(text):
        spans.append((start, len(text)))
    return spans


# --------------------------------------------------------------------------
# Numbers in words
# --------------------------------------------------------------------------

ONES = ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen "
        "fifteen sixteen seventeen eighteen nineteen").split()
TENS = "- - twenty thirty forty fifty sixty seventy eighty ninety".split()
MONTHS = "January February March April May June July August September October November December".split()
MONTH_RE = ("(?:%s|Jan\\.|Feb\\.|Mar\\.|Apr\\.|Aug\\.|Sept?\\.|Oct\\.|Nov\\.|Dec\\.)" % "|".join(MONTHS))
ORDINAL_SPECIAL = {"one": "first", "two": "second", "three": "third", "five": "fifth", "eight": "eighth",
                   "nine": "ninth", "twelve": "twelfth"}


def num_words(n):
    if n < 20:
        return ONES[n]
    if n < 100:
        return TENS[n // 10] + ("-" + ONES[n % 10] if n % 10 else "")
    if n < 1000:
        return ONES[n // 100] + " hundred" + (" and " + num_words(n % 100) if n % 100 else "")
    for size, name in ((10 ** 12, "trillion"), (10 ** 9, "billion"), (10 ** 6, "million"), (1000, "thousand")):
        if n >= size:
            rest = n % size
            tail = ""
            if rest:
                tail = (" and " if rest < 100 else " ") + num_words(rest)
            return num_words(n // size) + " " + name + tail


def ordinal_words(n):
    words = num_words(n)
    head, sep, last = re.match(r"^(.*?)([ \-]?)([a-z]+)$", words).groups()
    if last in ORDINAL_SPECIAL:
        last = ORDINAL_SPECIAL[last]
    elif last.endswith("y"):
        last = last[:-1] + "ieth"
    else:
        last += "th"
    return head + sep + last


def year_words(n):
    if n < 1000 or n > 2099 or 2000 <= n <= 2009:
        return num_words(n)
    high, low = n // 100, n % 100
    if n % 1000 == 0:
        return num_words(n)
    if low == 0:
        return num_words(high) + " hundred"
    if low < 10:
        return num_words(high) + " oh " + ONES[low]
    return num_words(high) + " " + num_words(low)


def number_to_speech(s):
    s = s.replace(",", "")
    if "." in s:
        whole, frac = s.split(".", 1)
        return num_words(int(whole or 0)) + " point " + " ".join(ONES[int(c)] for c in frac)
    if len(s) > 1 and s[0] == "0":
        return " ".join(ONES[int(c)] for c in s)
    if len(s) > 15:
        return " ".join(ONES[int(c)] for c in s)
    return num_words(int(s))


def roman_value(s):
    values = {"I": 1, "V": 5, "X": 10, "L": 50, "C": 100, "D": 500, "M": 1000}
    total = 0
    for i, c in enumerate(s):
        v = values[c]
        total += -v if i + 1 < len(s) and values[s[i + 1]] > v else v
    return total


# --------------------------------------------------------------------------
# Word lists (written for this tool)
# --------------------------------------------------------------------------

# word: (risk weight, first sense, second sense)
HOMOGRAPHS = {
    "read": (3, "present: reed", "past: red"),
    "lead": (5, "to guide: leed", "the metal: led"),
    "live": (4, "to be alive: liv", "happening now: lyve"),
    "wind": (5, "moving air: wind (short i)", "to turn: wynd"),
    "wound": (4, "an injury: woond", "turned: wownd"),
    "tear": (5, "from the eye: teer", "to rip: tair"),
    "bow": (5, "ribbon, weapon: boh", "to bend, ship front: bow as in cow"),
    "row": (4, "a line, to paddle: roh", "a quarrel: row as in cow"),
    "sow": (3, "to plant: soh", "a pig: sow as in cow"),
    "bass": (4, "low sound: base", "the fish: bass as in gas"),
    "dove": (2, "the bird: duv", "jumped: dohv"),
    "close": (2, "to shut: cloze", "near: clohss"),
    "minute": (2.5, "60 seconds: MIN-it", "very small: my-NEWT"),
    "object": (2, "a thing: OB-ject", "to protest: ob-JECT"),
    "record": (2, "a noun: REC-ord", "a verb: re-CORD"),
    "desert": (3, "dry land: DEZ-ert", "to leave: de-ZERT"),
    "present": (1.5, "gift, now: PREZ-ent", "to show: pre-ZENT"),
    "produce": (2, "goods: PROD-uce", "to make: pro-DUCE"),
    "refuse": (2, "to say no: re-FUZE", "rubbish: REF-use"),
    "content": (1.5, "what is inside: CON-tent", "satisfied: con-TENT"),
    "contract": (1.5, "an agreement: CON-tract", "to shrink: con-TRACT"),
    "convict": (2, "a prisoner: CON-vict", "to find guilty: con-VICT"),
    "conduct": (1.5, "behaviour: CON-duct", "to lead: con-DUCT"),
    "permit": (1.5, "a licence: PER-mit", "to allow: per-MIT"),
    "subject": (1, "a topic: SUB-ject", "to force on: sub-JECT"),
    "perfect": (1, "without fault: PER-fect", "to improve: per-FECT"),
    "project": (1.5, "a plan: PROJ-ect", "to throw: pro-JECT"),
    "rebel": (2, "a person: REB-el", "to resist: re-BEL"),
    "separate": (1.5, "apart: SEP-rit", "to divide: SEP-a-rate"),
    "estimate": (1.2, "a noun: ES-ti-mit", "a verb: ES-ti-mate"),
    "graduate": (1.5, "a noun: GRAD-u-it", "a verb: GRAD-u-ate"),
    "moderate": (1.2, "medium: MOD-er-it", "to control: MOD-er-ate"),
    "deliberate": (1.2, "on purpose: de-LIB-er-it", "to think: de-LIB-er-ate"),
    "elaborate": (1.2, "detailed: e-LAB-o-rit", "to explain more: e-LAB-o-rate"),
    "alternate": (1.5, "every other: OL-ter-nit", "to take turns: OL-ter-nate"),
    "excuse": (1.2, "a reason: ex-KEWS", "to forgive: ex-KEWZ"),
    "abuse": (1.5, "a noun: a-BEWS", "a verb: a-BEWZ"),
    "invalid": (3, "a sick person: IN-va-lid", "not valid: in-VAL-id"),
    "entrance": (2, "a door: EN-trance", "to charm: en-TRANCE"),
    "polish": (2, "to shine: POL-ish", "from Poland: POH-lish"),
    "does": (0.4, "from do: duz", "female deer: dohz"),
    "august": (1, "the month: AW-gust", "noble: aw-GUST"),
    "incense": (2, "a smell: IN-cense", "to anger: in-CENSE"),
    "sewer": (3, "a drain: SOO-er", "one who sews: SOH-er"),
    "resume": (3, "to go on: re-ZOOM", "a CV: REZ-u-may"),
    "digest": (1.5, "a noun: DIE-jest", "a verb: die-JEST"),
    "increase": (1, "a noun: IN-crease", "a verb: in-CREASE"),
    "insult": (1, "a noun: IN-sult", "a verb: in-SULT"),
    "progress": (1, "a noun: PROG-ress", "a verb: pro-GRESS"),
    "protest": (1.2, "a noun: PRO-test", "a verb: pro-TEST"),
    "suspect": (1.2, "a person: SUS-pect", "to doubt: sus-PECT"),
    "attribute": (1.5, "a quality: AT-tri-bute", "to credit: at-TRIB-ute"),
    "learned": (1.2, "past of learn: lurnd", "scholarly: LUR-nid"),
    "blessed": (1.5, "past of bless: blest", "holy: BLESS-id"),
    "aged": (1.2, "grown old by: ayjd", "very old: AY-jid"),
    "beloved": (1, "one syllable less: be-LUVD", "be-LUV-id"),
    "crooked": (0.8, "bent: CROOK-id", "past of crook: crookt"),
    "ragged": (0.8, "torn: RAG-id", "teased: ragd"),
    "axes": (1.5, "tools: AX-iz", "of an axis: AX-eez"),
    "bases": (1, "of a base: BASE-iz", "of a basis: BASE-eez"),
    "buffet": (2, "a meal: boo-FAY", "to hit: BUF-it"),
    "console": (1.5, "to comfort: con-SOLE", "a panel: CON-sole"),
    "compound": (1, "a mix: COM-pound", "to make worse: com-POUND"),
}
HOMOGRAPH_FORMS = {"reads": "read", "leads": "lead", "lives": "live", "winds": "wind", "winding": "wind",
                   "wounds": "wound", "tears": "tear", "tearing": "tear", "bows": "bow", "rows": "row", "closes": "close", "minutes": "", "objects": "object",
                   "records": "record"}

FOREIGN_PHRASES = [
    "raison d'\u00eatre", "d\u00e9j\u00e0 vu", "joie de vivre", "faux pas", "coup d'\u00e9tat", "coup de gr\u00e2ce", "en masse",
    "en route", "vis-\u00e0-vis", "vis-a-vis", "bona fide", "ad hoc", "ad infinitum", "inter alia", "status quo",
    "modus operandi", "per se", "quid pro quo", "carte blanche", "tout ensemble", "fait accompli", "nom de plume",
    "pro bono", "sine qua non", "in situ", "de facto", "ex officio", "hors d'oeuvre", "bon voyage", "au revoir",
    "c'est la vie", "je ne sais quoi", "l'homme", "mon dieu", "mein gott", "amour propre", "savoir faire",
    "outr\u00e9", "bourgeois", "rendezvous", "fianc\u00e9", "fianc\u00e9e", "na\u00efve", "chaise longue", "entre nous",
    "billet-doux", "nouveau riche", "qui vive", "tete-a-tete", "t\u00eate-\u00e0-t\u00eate",
]

# Capitalised words that any English narrator knows. Never reported as names.
KNOWN_CAPS = set("""i i'm i'll i've i'd o oh ah god lord christmas easter sunday monday tuesday wednesday thursday
friday saturday january february march april may june july august september october november december english
england british britain american america french france german germany italian italy spanish spain europe european
london paris new york mr mrs ms dr sir lady miss madam king queen prince princess captain colonel doctor professor
uncle aunt father mother chapter book part street road house hall park square church river mount lake island north
south east west christian bible heaven the a an and but or of in on at to for with from by yes no st he she it we you they them his her hers its our your their my me him us who whom whose what which when
where why how if then than so as that this these those there here not nor now too very all any some each every both
few more most other another such only own same just still yet also even ever never again once is am are was were be
been being have has had do does did will would shall should can could may might must let thus however therefore
indeed perhaps though although because while until unless since after before upon into over under about above below
between through during without within against toward towards well why one two three four five six seven eight nine
ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty thirty forty fifty sixty
seventy eighty ninety hundred thousand million first second third last next""".split())

# Common English first names and places: usually said correctly, ranked low.
FAMILIAR_NAMES = set("""john james william george charles thomas henry robert edward richard joseph frank harry arthur
albert fred walter david michael peter paul mark luke matthew andrew simon stephen philip samuel daniel benjamin jack
tom bill bob jim joe sam ben mary anne ann anna elizabeth margaret jane sarah alice emma lucy helen catherine
katherine kate grace rose julia laura clara ellen emily eliza maria susan edith mabel ada dorothy florence louisa
charlotte caroline victoria martha ruth smith jones brown wilson taylor williams clark johnson davis miller moore anderson jackson white harris martin thompson robinson
walker wright hall green wood holmes watson franklin baker
boston philadelphia america england london oxford cambridge scotland ireland india china australia africa russia
canada virginia california chicago washington jersey pennsylvania york carolina maryland paris france
louis george indians english french american british parliament georgia""".split())

TITLES = {"mr": "Mister", "mrs": "Missus", "messrs": "Messieurs", "prof": "Professor", "rev": "Reverend",
          "capt": "Captain", "col": "Colonel", "gen": "General", "lt": "Lieutenant", "sgt": "Sergeant",
          "mt": "Mount", "hon": "Honourable", "gov": "Governor"}

UNITS = {"km": ("kilometre", "kilometres"), "cm": ("centimetre", "centimetres"), "mm": ("millimetre", "millimetres"),
         "m": ("metre", "metres"), "kg": ("kilogram", "kilograms"), "mg": ("milligram", "milligrams"),
         "g": ("gram", "grams"), "ml": ("millilitre", "millilitres"), "l": ("litre", "litres"),
         "lb": ("pound", "pounds"), "lbs": ("pound", "pounds"), "oz": ("ounce", "ounces"), "ft": ("foot", "feet"),
         "in.": ("inch", "inches"), "yds": ("yard", "yards"), "yd": ("yard", "yards"),
         "mph": ("mile per hour", "miles per hour"), "km/h": ("kilometre per hour", "kilometres per hour"),
         "mi": ("mile", "miles"), "GB": ("gigabyte", "gigabytes"), "MB": ("megabyte", "megabytes"),
         "kHz": ("kilohertz", "kilohertz"), "Hz": ("hertz", "hertz"), "\u00b0C": ("degree Celsius", "degrees Celsius"),
         "\u00b0F": ("degree Fahrenheit", "degrees Fahrenheit"), "\u00b0": ("degree", "degrees")}

CURRENCY = {"$": ("dollar", "dollars", "cent", "cents"), "\u00a3": ("pound", "pounds", "penny", "pence"),
            "\u20ac": ("euro", "euros", "cent", "cents"), "\u00a5": ("yen", "yen", "", "")}

SYMBOLS = {"&": "and", "%": "percent", "\u00a7": "section", "#": "number", "@": "at", "=": "equals",
           "+": "plus", "\u00d7": "times", "\u00f7": "divided by", "\u00bd": "one half", "\u00bc": "one quarter",
           "\u00be": "three quarters", "~": "about", "\u00a9": "copyright", "\u00ae": "registered", "\u2122": "trade mark",
           "|": "", "*": "", "^": "", "<": "less than", ">": "greater than", "\\": "", "/": "slash"}


# --------------------------------------------------------------------------
# Scan
# --------------------------------------------------------------------------

KIND_INFO = OrderedDict([
    ("name", ("Names and invented words", "The voice has to guess how to say a word it may never have heard, and it may say it differently each time.")),
    ("homograph", ("Words with two pronunciations", "The spelling is the same for two sounds. The voice picks one from context and can pick the wrong one.")),
    ("foreign", ("Foreign words and accented letters", "An English voice often reads foreign words with English spelling rules.")),
    ("abbreviation", ("Abbreviations", "An abbreviation can be spelled out letter by letter, or read as the wrong word.")),
    ("acronym", ("Acronyms", "Some are said as a word, some letter by letter. The voice has to guess which.")),
    ("roman", ("Roman numerals", "They can come out as letters, or as the wrong kind of number.")),
    ("currency", ("Money", "The order of the words changes when money is said aloud.")),
    ("date", ("Dates", "Dates have several spoken forms and the day often needs to be an ordinal.")),
    ("time", ("Times", "A colon or a.m. can be read as a pause or as letters.")),
    ("year", ("Years", "A year can be read as a plain number.")),
    ("unit", ("Numbers with units", "The unit can be read as letters.")),
    ("number", ("Numbers", "Long numbers, ordinals, decimals and ranges are read in different ways.")),
    ("symbol", ("Symbols", "A symbol may be skipped or named in a strange way.")),
    ("url", ("Web and email addresses", "Addresses are hard to listen to and are often mangled.")),
    ("caps", ("Words in capitals", "Capitals can make the voice spell the word letter by letter or shout it.")),
    ("long", ("Very long sentences", "The voice can lose its tune, breathe in odd places or drop words.")),
    ("break", ("Scene breaks and lone punctuation", "The voice may read the characters aloud, make a noise, or leave no pause at all.")),
])


class Item:
    __slots__ = ("kind", "written", "count", "chapter", "chapters", "example", "span", "why", "spoken",
                 "forms", "risk", "note")

    def __init__(self, kind, written):
        self.kind = kind
        self.written = written
        self.count = 0
        self.chapter = 0
        self.chapters = set()
        self.example = ""
        self.span = (0, 0)
        self.why = ""
        self.spoken = ""
        self.forms = []
        self.risk = 1.0
        self.note = ""

    @property
    def score(self):
        return self.risk * math.sqrt(self.count) + (0.3 if self.count > 1 else 0)


class Scanner:
    def __init__(self, chapters):
        self.items = OrderedDict()
        self.chapters = []
        self.italic_spans = []
        self.tables = []
        for c in chapters:
            paras = []
            for p in c["paras"]:
                text, italics = strip_italics(p)
                if text.count("|") >= 4:
                    self.tables.append((len(self.chapters), len(paras)))
                    text = " ".join(text.replace("|", " ").split())
                self.italic_spans.extend((len(self.chapters), len(paras), s) for s in italics)
                paras.append(text)
            self.chapters.append({"title": c["title"], "paras": paras, "headings": c.get("headings", 0)})
        self.lower = Counter()
        self.capital = Counter()
        for c in self.chapters:
            for p in c["paras"]:
                for w in WORD_RE.findall(p):
                    w = w.replace("\u2019", "'")
                    if w[0].islower():
                        self.lower[w.lower()] += 1
                    else:
                        self.capital[w.lower()] += 1
        self.trigrams = Counter()
        for w in self.lower:
            if w.isalpha() and w.isascii():
                padded = "^%s$" % w
                for i in range(len(padded) - 2):
                    self.trigrams[padded[i:i + 3]] += 1
        self.lower_total = len(self.lower)

    # -- recording ---------------------------------------------------------

    def add(self, kind, written, ci, sentence, start, end, spoken="", risk=1.0, why="", note=""):
        key = (kind, written)
        item = self.items.get(key)
        if item is None:
            item = self.items[key] = Item(kind, written)
            item.chapter = ci
            item.example, item.span = clip(sentence, start, end)
            item.why = why or KIND_INFO[kind][1]
            item.risk = risk
            item.note = note
        item.count += 1
        item.chapters.add(ci)
        item.risk = max(item.risk, risk)
        item.forms.append(spoken)
        return item

    # -- names -------------------------------------------------------------

    def oddness(self, word):
        """0 for a spelling like the rest of the book, 1 for a very unusual one."""
        w = word.lower()
        odd = 0.0
        if not w.isascii():
            odd += 0.6
        plain = strip_accents(w)
        if re.search(r"[a-z]'[a-z]{3,}", plain):
            odd += 0.4
        if re.search(r"^(?:x|mn|pn|ps|pt|tl|ts|zh|ng|kv|sv|cz|sz)|q(?!u)|[^aeiouy\-']{4,}|[aeiou]{3,}|kh|zh|dh|[aiu]{2}(?![rl])", plain):
            odd += 0.35
        if self.lower_total > 500:
            padded = "^%s$" % re.sub(r"[^a-z]", "", plain)
            grams = [padded[i:i + 3] for i in range(len(padded) - 2)]
            if grams:
                odd += 1.4 * sum(1 for g in grams if self.trigrams[g] < 2) / len(grams)
        return min(odd, 1.0)

    def is_name(self, word):
        w = word.replace("\u2019", "'")
        if len(w) < 2 or not w[0].isupper() or any(c.isdigit() for c in w):
            return False
        if w.isupper() and len(w) > 1:
            return False
        low = w.lower()
        if low in KNOWN_CAPS:
            return False
        if "'" in low and low.split("'")[0] in ("i", "you", "we", "they", "he", "she", "it", "that", "there",
                                                  "what", "don", "can", "won", "isn", "didn", "let", "here", "who"):
            return False
        if "-" in low and all(self.lower[p] or p in KNOWN_CAPS for p in low.split("-")):
            return False
        for suffix, add in (("", ""), ("s", ""), ("es", ""), ("ies", "y"), ("ed", ""), ("ing", ""),
                            ("ly", ""), ("er", ""), ("est", ""), ("d", "")):
            if low.endswith(suffix):
                stem = low[:len(low) - len(suffix)] + add
                if len(stem) > 2 and self.lower[stem] and self.lower[stem] * 20 >= self.capital[low]:
                    return False
        return True

    def find_names(self):
        seen_mid = set()
        occurrences = OrderedDict()
        for ci, c in enumerate(self.chapters):
            for pi, p in enumerate(c["paras"]):
                heading = pi < c["headings"]
                for s0, s1 in split_sentences(p):
                    sentence = p[s0:s1]
                    letters = [ch for ch in sentence if ch.isalpha()]
                    title_case = len(sentence.split()) < 12 and sum(
                        1 for w in sentence.split() if w[:1].isupper()) * 10 >= len(sentence.split()) * 7
                    if not letters:
                        continue
                    for m in WORD_RE.finditer(sentence):
                        word = re.sub(r"['\u2019]s$|['\u2019]$", "", m.group(0))
                        if not self.is_name(word):
                            continue
                        before = sentence[:m.start()].rstrip()
                        opening = (not before or before[-1] in "\"'\u201c\u2018([\u2014:.!?" or
                                   sentence[:m.start()].endswith(("\u201c", "\u2018", '"', "--")))
                        if not opening and not heading and not title_case:
                            seen_mid.add(word)
                        occurrences.setdefault(word, []).append((ci, sentence, m.start(), m.start() + len(word)))
        for word, places in occurrences.items():
            if word not in seen_mid:
                continue
            low = word.lower().replace("\u2019", "'")
            odd = self.oddness(word)
            # A familiar looking spelling is rarely a problem, however often it comes.
            risk = 0.5 + 4.5 * odd ** 1.5
            why = ""
            if low in FAMILIAR_NAMES:
                risk = 0.15
                why = "A common name. Most voices say it well."
            elif odd >= 0.45:
                why = "The spelling is unusual for this book, so the voice is likely to guess."
            for ci, sentence, a, b in places:
                self.add("name", word, ci, sentence, a, b, risk=risk, why=why,
                         note="write how it should sound, for example her-MY-oh-nee")

    # -- everything found by pattern --------------------------------------

    def find_patterns(self):
        for ci, c in enumerate(self.chapters):
            for pi, p in enumerate(c["paras"]):
                if SCENE_BREAK.match(p) or LONE_PUNCT.match(p):
                    label = p.strip()[:30]
                    prev = c["paras"][pi - 1][-60:] if pi else ""
                    shown = (prev + "  " + p).strip()
                    self.add("break", label, ci, shown, len(shown) - len(p.strip()), len(shown), risk=3.0,
                             note="use a pause instead, or delete the line")
                    continue
                sentences = split_sentences(p)
                for s0, s1 in sentences:
                    sentence = p[s0:s1]
                    words = len(WORD_RE.findall(sentence))
                    if words > 60:
                        key = "%d words: %s..." % (words, " ".join(sentence.split()[:5]))
                        self.add("long", key, ci, sentence, 0, 0, risk=1.5 + (words - 60) / 40.0,
                                 note="consider splitting it in your copy")
                    self.scan_sentence(ci, sentence, pi < c["headings"])

    def scan_sentence(self, ci, s, heading):
        taken = []

        def free_span(a, b):
            return all(b <= x or a >= y for x, y in taken)

        def hit(kind, m, spoken="", risk=1.0, why="", note="", written=None, group=0):
            a, b = m.span(group)
            if not free_span(a, b):
                return False
            taken.append((a, b))
            self.add(kind, written or s[a:b], ci, s, a, b, spoken=spoken, risk=risk, why=why, note=note)
            return True

        def each(pattern, flags=0):
            return re.finditer(pattern, s, flags)

        # Web and email addresses
        for m in each(r"\b[\w.+\-]+@[\w\-]+(?:\.[\w\-]+)+|\b(?:https?://|www\.)[^\s<>\"\u201d)]*[\w/]|\b[\w\-]+\.(?:com|org|net|io|edu|gov|co\.uk)\b(?:/[^\s\"\u201d)]*[\w/])?"):
            spoken = re.sub(r"^https?://", "", m.group(0))
            spoken = spoken.replace("@", " at ").replace(".", " dot ").replace("/", " slash ").strip()
            hit("url", m, spoken, risk=5)

        # Dates
        for m in each(r"\b(%s) (\d{1,2})(?:st|nd|rd|th)?\b(?:, ?(\d{4}))?(?![:\d])" % MONTH_RE):
            month, day, year = m.group(1), int(m.group(2)), m.group(3)
            if 1 <= day <= 31:
                full = {"Jan.": "January", "Feb.": "February", "Mar.": "March", "Apr.": "April", "Aug.": "August",
                        "Sep.": "September", "Sept.": "September", "Oct.": "October", "Nov.": "November",
                        "Dec.": "December"}.get(month, month)
                spoken = "%s the %s" % (full, ordinal_words(day))
                if year:
                    spoken += ", " + year_words(int(year))
                hit("date", m, spoken, risk=2.5)
        for m in each(r"\b(\d{1,2})(?:st|nd|rd|th)? (%s)\b(?:,? (\d{4}))?" % MONTH_RE):
            day = int(m.group(1))
            if 1 <= day <= 31:
                spoken = "the %s of %s" % (ordinal_words(day), m.group(2))
                if m.group(3):
                    spoken += ", " + year_words(int(m.group(3)))
                hit("date", m, spoken, risk=2.5)
        for m in each(r"\b\d{1,4}[/\-]\d{1,2}[/\-]\d{2,4}\b"):
            hit("date", m, risk=3.5, note="write the date in words, the order of day and month is not known")

        # "1726/7": the old and new way of counting the year.
        for m in each(r"\b(1[5-7]\d\d)[/\-](\d)\b"):
            hit("date", m, "%s, %s" % (year_words(int(m.group(1))), ONES[int(m.group(2))]), risk=3.0,
                note="a double year")

        # Times
        for m in each(r"\b([01]?\d|2[0-3])[:]([0-5]\d)(?:\s?([AaPp])\.?\s?[Mm]\b\.?)?"):
            h, mm, half = int(m.group(1)), int(m.group(2)), m.group(3)
            spoken = num_words(h) + (" o'clock" if mm == 0 and not half else "" if mm == 0 else
                                     " oh " + ONES[mm] if mm < 10 else " " + num_words(mm))
            if half:
                spoken += " %s M" % half.upper()
            hit("time", m, spoken, risk=2.5)
        for m in each(r"\b(\d{1,2})\s?([AaPp])\.\s?[Mm]\."):
            hit("time", m, "%s %s M" % (num_words(int(m.group(1))), m.group(2).upper()), risk=2.5)

        # Money
        for m in each(r"([$\u00a3\u20ac\u00a5])\s?(\d{1,3}(?:,\d{3})+|\d+)(?:\.(\d{2}))?(?:\s(hundred|thousand|million|billion)\b)?"):
            one, many, cent, cents = CURRENCY[m.group(1)]
            n = int(m.group(2).replace(",", "")) if len(m.group(2)) < 20 else 0
            if m.group(4):
                spoken = "%s %s %s" % (number_to_speech(m.group(2) + ("." + m.group(3).rstrip("0") if m.group(3) and m.group(3) != "00" else "")), m.group(4), many)
            else:
                spoken = "%s %s" % (num_words(n), one if n == 1 else many)
                if m.group(3) and int(m.group(3)) and cent:
                    c = int(m.group(3))
                    spoken += " and %s %s" % (num_words(c), cent if c == 1 else cents)
            hit("currency", m, spoken, risk=3.5)
        for m in each(r"\b(\d+)([sd])\.(?: (\d{1,2})d\.)?"):
            n = int(m.group(1))
            one, many = ("shilling", "shillings") if m.group(2) == "s" else ("penny", "pence")
            if m.group(2) == "s" and n >= 1000:
                continue
            spoken = "%s %s" % (num_words(n), one if n == 1 else many)
            if m.group(3):
                spoken += " and %s pence" % num_words(int(m.group(3)))
            hit("currency", m, spoken, risk=3.5, note="old British money")

        # Numbers with units
        units = "|".join(re.escape(u) for u in sorted(UNITS, key=len, reverse=True))
        for m in each(r"(?<![\w.,])(\d{1,3}(?:,\d{3})+|\d+(?:\.\d+)?)\s?(%s)(?![\w])" % units):
            unit = m.group(2)
            value = m.group(1)
            spoken = number_to_speech(value) + " " + UNITS[unit][0 if value == "1" else 1]
            hit("unit", m, spoken, risk=3)

        # Roman numerals
        for m in each(r"\b(Chapter|CHAPTER|Book|BOOK|Part|PART|Act|ACT|Scene|SCENE|Volume|VOLUME|Vol\.|Stave|STAVE|Letter|LETTER|War|Section|SECTION|Canto|Psalm)\s+([IVXLC]+)\b"):
            if UPPER_ROMAN.match(m.group(2)):
                lead = "Volume" if m.group(1) == "Vol." else m.group(1)
                hit("roman", m, "%s %s" % (lead, num_words(roman_value(m.group(2)))), risk=3)
        for m in each(r"\b([A-Z][a-z]+)\s+([IVX]{1,6})\b(?![\-'\u2019])"):
            roman = m.group(2)
            if not UPPER_ROMAN.match(roman):
                continue
            after = s[m.end():m.end() + 8]
            if roman == "I" or (roman in ("V", "X") and after.startswith(".")):
                continue
            if self.lower[m.group(1).lower()] > 2 or m.group(1).lower() in ("and", "but", "then", "so", "if", "when"):
                continue
            hit("roman", m, "%s the %s" % (m.group(1), ordinal_words(roman_value(roman))), risk=5)
        for m in each(r"^\s*([IVXLC]{1,7})\.(?=\s|$)"):
            if UPPER_ROMAN.match(m.group(1)) and (heading or len(m.group(1)) > 1 or len(s.strip()) <= 8):
                hit("roman", m, num_words(roman_value(m.group(1))) + ".", risk=2.5, note="a heading or list number",
                    written=m.group(0).strip(), group=0)
        for m in each(r"(?<![\w.'\u2019])(?=[IVX]{2,})[IVXL]+(?![\w'\u2019])"):
            if UPPER_ROMAN.match(m.group(0)):
                hit("roman", m, risk=3, note="say whether this is a number or an ordinal")

        # Abbreviations
        for m in each(r"\bSt\."):
            before = re.search(r"([A-Z][a-z'\u2019]+)\s+$", s[:m.start()])
            after = re.match(r"\s*([A-Z])", s[m.end():])
            full = re.search(r"St\.\s+[A-Z][a-z'\u2019]+", s[m.start():])
            if before and before.group(1) not in ("The", "At", "In", "To", "Of", "On") and not after:
                taken.append(m.span())
                w = before.group(1) + " St."
                self.add("abbreviation", w, ci, s, before.start(1), m.end(), spoken=before.group(1) + " Street",
                         risk=4.5, note="Street or Saint")
            elif after and full:
                w = full.group(0)
                if free_span(m.start(), m.start() + len(w)):
                    taken.append((m.start(), m.start() + len(w)))
                    self.add("abbreviation", w, ci, s, m.start(), m.start() + len(w),
                             spoken="Saint" + w[3:], risk=4, note="Saint or Street, please check")
            else:
                hit("abbreviation", m, risk=4.5, note="Street or Saint")
        for m in each(r"\bDr\."):
            before = re.search(r"[A-Z][a-z]+\s+$", s[:m.start()])
            after = re.match(r"\s*[A-Z]", s[m.end():])
            hit("abbreviation", m, "Doctor" if after else ("Drive" if before else "Doctor"), risk=1.5)
        for m in each(r"\b(Nos?\.)\s?(\d+)"):
            word = "Number" if m.group(1) == "No." else "Numbers"
            hit("abbreviation", m, "%s %s" % (word, number_to_speech(m.group(2))), risk=4)
        for pattern, spoken, risk in (
                (r"\be\.\s?g\.", "for example", 3), (r"\bi\.\s?e\.", "that is", 3), (r"\bviz\.", "namely", 4.5),
                (r"&c\.", "et cetera", 5), (r"\betc\.", "et cetera", 1.5), (r"\bvs\.", "versus", 2.5),
                (r"\bcf\.", "compare", 3.5), (r"\bibid\.", "in the same place", 3.5), (r"\bapprox\.", "approximately", 2),
                (r"\bEsq\.", "Esquire", 3.5), (r"\bJr\.", "Junior", 2), (r"\bSr\.", "Senior", 2),
                (r"\bCo\.", "Company", 2.5), (r"\bLtd\.", "Limited", 2.5), (r"\bInc\.", "Incorporated", 2),
                (r"\bult\.", "of last month", 4), (r"\binst\.", "of this month", 4), (r"\bprox\.", "of next month", 4)):
            for m in each(pattern):
                hit("abbreviation", m, spoken, risk=risk)
        for m in each(r"\b(Mr|Mrs|Messrs|Prof|Rev|Capt|Col|Gen|Lt|Sgt|Mt|Hon|Gov)\."):
            risk = 0.15 if m.group(1) in ("Mr", "Mrs") else 1.0
            hit("abbreviation", m, TITLES[m.group(1).lower()], risk=risk)
        for m in each(r"(?<![\w.])(?:[A-Z]\.){2,}(?![\w])|(?<![\w.])(?:[A-Z]\. ){1,3}(?=[A-Z][a-z])"):
            text = m.group(0).strip()
            a = m.start()
            if free_span(a, a + len(text)) and not re.match(r"^I\.$", text):
                taken.append((a, a + len(text)))
                spoken = " ".join(text.replace(".", " ").split())
                self.add("abbreviation", text, ci, s, a, a + len(text), spoken=spoken, risk=1.2, note="initials")

        # Numbers and years
        for m in each(r"(?<![\w.,$\u00a3\u20ac])(\d+)\s?[\-\u2013]\s?(\d+)(?![\w]|[.,]\d)"):
            hit("number", m, "%s to %s" % (year_words(int(m.group(1))) if len(m.group(1)) == 4 else number_to_speech(m.group(1)),
                                            year_words(int(m.group(2))) if len(m.group(2)) == 4 else number_to_speech(m.group(2))),
                risk=2.5, note="a range or a score")
        for m in each(r"(?<![\w.,])(\d+)(st|nd|rd|th|d)\b", re.I):
            if len(m.group(1)) < 16:
                hit("number", m, ordinal_words(int(m.group(1))), risk=1.5)
        year_before = r"(?:\b(?:in|In|since|Since|year|until|till|circa|summer of|winter of|spring of|autumn of|of %s|%s|Anno|A\.D\.))\s*,?\s*$" % ("|".join(MONTHS), "|".join(MONTHS))
        for m in each(r"(?<![\w.,\-])(1[1-9]\d\d|20\d\d)(s)?(?![\w\-]|[.,]\d)"):
            n = int(m.group(1))
            if m.group(2):
                spoken = year_words(n)
                spoken = spoken[:-1] + "ies" if spoken.endswith("y") else spoken + "s"
                hit("year", m, spoken, risk=2.5)
            elif re.search(year_before, s[:m.start()]) or (1700 <= n <= 1999 and not re.match(r"\s+[a-z]+s\b", s[m.end():])):
                hit("year", m, year_words(n), risk=2.0)
        for m in each(r"(?<![\w.,])(\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+(?:\.\d+)?)(?![\w]|[.,]\d)"):
            raw = m.group(1)
            risk = 2.5 if "." in raw or len(raw) > 4 else 1.0
            if len(raw) == 1:
                risk = 0.15
            hit("number", m, number_to_speech(raw), risk=risk)
        for m in each(r"\b[A-Za-z]*\d[\w]*"):
            hit("number", m, risk=2.5, note="letters and digits mixed")

        # Symbols
        for m in each("[%s]" % re.escape("".join(SYMBOLS))):
            sym = m.group(0)
            if sym == "/" and not re.match(r"\w/\w", s[max(0, m.start() - 1):m.end() + 1]):
                continue
            if sym == "*" and SCENE_BREAK.match(s):
                continue
            risk = 1.5 if sym in "&%" else 3.0
            hit("symbol", m, SYMBOLS[sym], risk=risk)

        # Capitals
        if not heading:
            for m in each(r"(?<![\w\-])[A-Z][A-Z'\u2019]*[A-Z](?:[\s,\-]+(?:[A-Z][A-Z'\u2019]*[A-Z]|I|A)\b)*(?![\w])"):
                if not free_span(*m.span()):
                    continue
                text = m.group(0)
                words = re.findall(r"[A-Z'\u2019]+", text)
                if all(UPPER_ROMAN.match(w) for w in words):
                    continue
                known = [w for w in words if w.lower().replace("\u2019", "'") in self.lower
                         or w.lower() in KNOWN_CAPS or w.lower() in HOMOGRAPHS]
                whole_line_caps = not re.search(r"[a-z]", s)
                if len(words) == 1 and (not known or len(text) <= 2):
                    if len(text) > 8 and re.search(r"[AEIOUY]", text):
                        hit("caps", m, text.capitalize(), risk=2.5)
                        continue
                    spell = not re.search(r"[AEIOU]", text)
                    hit("acronym", m, " ".join(text) if spell else "", risk=3.5,
                        note="no vowels, so probably said letter by letter" if spell else "write S P A C E D letters or the word you want")
                else:
                    spoken = text.lower()
                    spoken = re.sub(r"\bi\b", "I", spoken)
                    if whole_line_caps or m.start() == 0:
                        spoken = spoken[:1].upper() + spoken[1:]
                    hit("caps", m, spoken, risk=2.0 if len(words) == 1 else 2.5)

        # Accented and foreign words
        lower_s = s.lower()
        for phrase in FOREIGN_PHRASES:
            start = lower_s.find(phrase)
            while start >= 0:
                end = start + len(phrase)
                if (start == 0 or not s[start - 1].isalnum()) and (end == len(s) or not s[end].isalnum()):
                    if free_span(start, end):
                        self.add("foreign", s[start:end], ci, s, start, end, risk=3.5, note="write how it should sound")
                start = lower_s.find(phrase, end)
        for m in WORD_RE.finditer(s):
            w = m.group(0)
            if not w.isascii() and any(unicodedata.decomposition(c) or c in "\u00e6\u0153\u00f8\u00df\u00c6\u0152\u00d8\u0142" for c in w if ord(c) > 127):
                if free_span(*m.span()) and ("name", w) not in self.items:
                    self.add("foreign", w, ci, s, m.start(), m.end(), risk=3.0, note="write how it should sound")
            elif any(ord(c) > 0x36F and c.isalpha() for c in w):
                if free_span(*m.span()):
                    self.add("foreign", w, ci, s, m.start(), m.end(), risk=5.0,
                             why="Letters from another alphabet. An English voice may skip them.", note="write it in Latin letters")

        # Two pronunciations
        for m in WORD_RE.finditer(s):
            low = m.group(0).lower()
            base = low if low in HOMOGRAPHS else HOMOGRAPH_FORMS.get(low)
            if not base or (low == "polish" and m.group(0)[0] == "P"):
                continue
            if low == "august" and m.group(0)[0] == "A":
                continue
            # "a minute" and "five minutes" are always said the usual way.
            if low == "minute" and re.search(r"\b(?:a|one|the|another|this|that|every|each|half a|per|last|next)\s+$", s[:m.start()], re.I):
                continue
            weight, first, second = HOMOGRAPHS[base]
            if low == "tears":
                weight = 1.5
            why = "Two sounds: %s; %s." % (first, second)
            if base == "read" and re.search(r"\b(?:has|have|had|was|were|be|been|is|are|am|got|'d|'ve)\s+(?:\w+ly\s+|never\s+|not\s+|ever\s+)?$", s[:m.start()], re.I):
                why += " Here it looks like the past form (red)."
            self.add("homograph", low, ci, s, m.start(), m.end(), risk=weight * 0.8, why=why,
                     note="change the sentence in the chapter file if the voice gets it wrong")

    def add_italics(self):
        """Italic words that never appear outside italics are often foreign."""
        inside = Counter()
        for _, _, span in self.italic_spans:
            for w in WORD_RE.findall(span):
                inside[w.lower()] += 1
        total = self.lower + self.capital
        for ci, pi, span in self.italic_spans:
            words = WORD_RE.findall(span)
            if not words or len(words) > 6:
                continue
            strange = [w for w in words if total[w.lower().replace("\u2019", "'")] <= inside[w.lower()]
                       and w.islower() and len(w) > 2 and self.oddness(w) >= 0.35]
            if not strange or len(strange) * 2 < len([w for w in words if len(w) > 2]):
                continue
            written = span.strip(" .,;:!?\"'\u201c\u201d\u2019()")
            p = self.chapters[ci]["paras"][pi]
            at = p.find(written)
            if at < 0 or ("foreign", written) in self.items or ("foreign", written.lower()) in self.items:
                continue
            s0, s1 = next(((a, b) for a, b in split_sentences(p) if a <= at < b), (0, len(p)))
            self.add("foreign", written, ci, p[s0:s1], at - s0, at - s0 + len(written), risk=3.0,
                     why="Printed in italics and not found elsewhere in the book. It looks like a foreign word.",
                     note="write how it should sound")

    def add_tables(self):
        for ci, pi in self.tables:
            text = self.chapters[ci]["paras"][pi]
            self.add("break", "table", ci, text[:200], 0, 0, risk=4.0,
                     why="A table. A voice reads the cells one after another, which makes no sense to a listener.",
                     note="rewrite it as sentences or leave it out")

    def run(self):
        self.add_tables()
        self.find_names()
        self.find_patterns()
        self.add_italics()
        for item in self.items.values():
            forms = set(item.forms)
            if len(forms) == 1:
                item.spoken = forms.pop()
            else:
                item.note = (item.note + "; " if item.note else "") + "said differently in different places, check each"
        return sorted(self.items.values(), key=lambda i: (-i.score, i.chapter, i.written))


def clip(sentence, start, end, width=220):
    """Shorten an example sentence, keeping the highlighted item inside."""
    if len(sentence) <= width:
        return sentence, (start, end)
    a = max(0, start - width // 2)
    b = min(len(sentence), max(end + width // 2, a + width))
    if a:
        a = sentence.find(" ", a, start) + 1 or a
    if b < len(sentence):
        cut = sentence.rfind(" ", end, b)
        b = cut if cut > 0 else b
    prefix = "\u2026" if a else ""
    return prefix + sentence[a:b] + ("\u2026" if b < len(sentence) else ""), (start - a + len(prefix), end - a + len(prefix))


def top_items(items, n=20, per_kind=8):
    out, used = [], Counter()
    for item in items:
        if used[item.kind] < per_kind:
            used[item.kind] += 1
            out.append(item)
            if len(out) == n:
                break
    return out


# --------------------------------------------------------------------------
# Writing files
# --------------------------------------------------------------------------

CSS = """
:root{color-scheme:light}
*{box-sizing:border-box}
body{margin:0;background:#f3ebdc;color:#2e1f3d;font:17px/1.6 system-ui,-apple-system,"Segoe UI",sans-serif;overflow-wrap:anywhere}
main{max-width:46rem;margin:0 auto;padding:2rem 1.1rem 4rem}
h1,h2,h3,summary{font-family:Georgia,"Palatino Linotype",Palatino,serif;line-height:1.25;font-weight:600}
h1{font-size:2rem;margin:0 0 .5rem}
h2{font-size:1.5rem;margin:2.8rem 0 .6rem;color:#85500d}
summary{font-size:1.3rem;cursor:pointer;margin:1.4rem 0 .4rem}
a{color:#85500d}
p{margin:.3rem 0}
ol,ul{list-style:none;padding:0;margin:0}
li{padding:.85rem 0;border-bottom:1px solid #d9c9a8}
.word{font-family:Georgia,"Palatino Linotype",serif;font-size:1.3rem;font-weight:700}
.meta{color:#6a5578}
.say{color:#85500d;font-weight:600}
q{font-family:Georgia,"Palatino Linotype",serif;display:block;margin:.3rem 0;quotes:none}
mark{background:none;color:#85500d;font-weight:700;text-decoration:underline;text-decoration-thickness:2px;text-underline-offset:3px}
del{color:#8a2b1d}
"""


def esc(s):
    return html.escape(s, quote=True)


def marked(text, span):
    a, b = span
    if b <= a:
        return esc(text)
    return esc(text[:a]) + "<mark>" + esc(text[a:b]) + "</mark>" + esc(text[b:])


def page(title, body):
    return ("<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">"
            "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">"
            "<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src 'unsafe-inline'\">"
            "<title>%s</title><style>%s</style></head><body><main>\n%s\n</main></body></html>\n"
            % (esc(title), CSS, body))


def item_html(item, titles, show_kind=False):
    times = plural(item.count, "time")
    where = "first in " + titles[item.chapter][:60]
    bits = [times, where]
    if show_kind:
        bits.insert(0, KIND_INFO[item.kind][0])
    out = ["<li><p><span class=\"word\">%s</span></p>" % esc(item.written),
           "<p class=\"meta\">%s</p>" % esc(" \u00b7 ".join(bits)),
           "<q>%s</q>" % marked(item.example, item.span),
           "<p>%s</p>" % esc(item.why)]
    if item.spoken:
        out.append("<p>Suggested: <span class=\"say\">%s</span></p>" % esc(item.spoken))
    elif item.note:
        out.append("<p class=\"meta\">To do: %s.</p>" % esc(item.note))
    out.append("</li>")
    return "".join(out)


def report_html(book_name, chapters, items, contents_skipped, per_section=60):
    titles = [c["title"] for c in chapters]
    words = sum(len(WORD_RE.findall(p)) for c in chapters for p in c["paras"])
    body = ["<h1>%s</h1>" % esc(book_name),
            "<p>%s, %s words. %s to look at.</p>" % (plural(len(chapters), "chapter"), format(words, ","), plural(len(items), "item")),
            "<p>These are places where a text to speech voice is likely to go wrong. A good voice gets many of them right. "
            "Listen to the ones at the top first. Edit <b>replacements.csv</b>, then run <b>apply</b>.</p>"]
    if contents_skipped:
        body.append("<p class=\"meta\">The table of contents was left out of the chapter files.</p>")
    top = top_items(items)
    body.append("<h2>Look at these %d first</h2><ol>" % len(top))
    body += [item_html(i, titles, True) for i in top]
    body.append("</ol><h2>Everything, by kind</h2>")
    for kind, (label, why) in KIND_INFO.items():
        group = [i for i in items if i.kind == kind]
        if not group:
            continue
        body.append("<details><summary>%s (%d)</summary><p>%s</p><ul>" % (esc(label), len(group), esc(why)))
        body += [item_html(i, titles) for i in group[:per_section]]
        body.append("</ul>")
        if len(group) > per_section:
            body.append("<p class=\"meta\">%d more in report.csv.</p>" % (len(group) - per_section))
        body.append("</details>")
    if not items:
        body.append("<p>Nothing risky was found.</p>")
    return page("Narration check: " + book_name, "\n".join(body))


def csv_safe(value):
    """Stop spreadsheet programs from running a cell as a formula."""
    s = str(value)
    return "'" + s if s[:1] in ("=", "+", "-", "@") else s


def csv_unsafe(value):
    return value[1:] if len(value) > 1 and value[0] == "'" and value[1] in "=+-@" else value


def write_text(path, text, encoding="utf-8"):
    with open(path, "w", encoding=encoding, newline="\n") as f:
        f.write(text)


def write_csv(path, header, rows):
    with open(path, "w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        for row in rows:
            w.writerow([csv_safe(x) for x in row])


def read_replacements(path):
    text = read_file_text(path)
    first = text.split("\n", 1)[0]
    delimiter = max(",;\t", key=first.count)
    rows = []
    reader = csv.DictReader(io.StringIO(text), delimiter=delimiter)
    if not reader.fieldnames or "written" not in reader.fieldnames or "spoken" not in reader.fieldnames:
        raise PrepError("%s needs the columns written and spoken." % path)
    for row in reader:
        written = csv_unsafe((row.get("written") or "").strip())
        if written:
            rows.append((written, csv_unsafe((row.get("spoken") or "").strip()), row.get("note") or ""))
    return rows


NO_REPLACEMENT_KINDS = {"homograph", "long", "break"}


def replacement_rows(items, old):
    rows, seen = [], set()
    for item in items:
        if item.kind in NO_REPLACEMENT_KINDS or item.written in seen:
            continue
        seen.add(item.written)
        spoken, note = item.spoken, item.note or KIND_INFO[item.kind][0]
        if item.written in old:
            spoken = old[item.written][0]
        rows.append((item.written, spoken, item.count, note))
    for written, (spoken, note) in old.items():
        if written not in seen and spoken:
            rows.append((written, spoken, 0, note or "added by you"))
    return rows


def slug(title):
    s = strip_accents(title).lower()
    s = re.sub(r"[^a-z0-9]+", "-", s).strip("-")
    return s[:50].strip("-") or "text"


def cmd_scan(args):
    book = os.path.abspath(args.book)
    chapters, contents_skipped = load_book(book)
    name = os.path.splitext(os.path.basename(book))[0]
    out = os.path.abspath(args.out) if args.out else os.path.join(os.path.dirname(book), name + "-prep")
    chapter_dir = os.path.join(out, "chapters")
    if os.path.normcase(book).startswith(os.path.normcase(chapter_dir) + os.sep):
        raise PrepError("The book is inside the output folder. Choose another folder with --out.")
    os.makedirs(chapter_dir, exist_ok=True)

    old = {}
    replacements = os.path.join(out, "replacements.csv")
    if os.path.exists(replacements):
        for written, spoken, note in read_replacements(replacements):
            old[written] = (spoken, note)

    for f in os.listdir(chapter_dir):
        if re.match(r"^\d{2,}-[a-z0-9\-]+\.txt$", f):
            os.remove(os.path.join(chapter_dir, f))
    scanner = Scanner(chapters)
    width = max(2, len(str(len(chapters))))
    for n, c in enumerate(scanner.chapters, 1):
        write_text(os.path.join(chapter_dir, "%0*d-%s.txt" % (width, n, slug(c["title"]))),
                   "\n\n".join(c["paras"]) + "\n")
    items = scanner.run()
    titles = [c["title"] for c in scanner.chapters]
    write_text(os.path.join(out, "report.html"), report_html(name, scanner.chapters, items, contents_skipped))
    write_csv(os.path.join(out, "report.csv"),
              ["rank", "kind", "written", "count", "chapter", "example", "why", "suggested"],
              [(n, KIND_INFO[i.kind][0], i.written, i.count, titles[i.chapter], i.example, i.why, i.spoken)
               for n, i in enumerate(items, 1)])
    write_csv(replacements, ["written", "spoken", "count", "note"], replacement_rows(items, old))
    print("%s, %s to look at." % (plural(len(chapters), "chapter"), plural(len(items), "item")))
    if old:
        print("Your spoken forms in replacements.csv were kept.")
    print("Open %s" % os.path.join(out, "report.html"))
    return 0


# --------------------------------------------------------------------------
# Apply
# --------------------------------------------------------------------------

TITLE_ABBREVIATIONS = re.compile(r"^(?:Mr|Mrs|Ms|Dr|St|Mt|Prof|Rev|Capt|Col|Gen|Lt|Sgt|Hon|Gov|Messrs|e\.g|i\.e|viz|cf|vs)\.|^(?:[A-Z]\.\s?)+$|^Nos?\.")


class Replacer:
    """All replacements happen in one pass, so one never changes another."""

    def __init__(self, rows):
        self.table = {}
        self.lower_table = {}
        patterns = []
        for written, spoken, _ in rows:
            if not spoken or spoken == written:
                continue
            self.table[written] = spoken
            variants = {written}
            if written == written.lower() and written != written.upper():
                variants |= {written[:1].upper() + written[1:], written.upper()}
                self.lower_table[written] = spoken
            elif written[:1].isupper() and written != written.upper():
                variants.add(written.upper())
            for v in variants:
                patterns.append(v)
        self.folded = {}
        for written, spoken in self.table.items():
            if written[:1].isupper() and written != written.upper():
                self.folded.setdefault(written.upper(), spoken)
        parts = []
        for v in sorted(set(patterns), key=len, reverse=True):
            p = re.escape(v)
            if re.match(r"\w", v):
                p = r"(?<!\w)" + p
                if v[0].isdigit():
                    p = r"(?<!\d[.,:])(?<![$\u00a3\u20ac\u00a5])" + p
            if re.search(r"\w$", v):
                p = p + r"(?!\w)"
                if v[-1].isdigit():
                    p += r"(?![.,:]\d)"
            parts.append(p)
        self.pattern = re.compile("|".join(parts)) if parts else None
        self.used = Counter()

    def replace(self, m):
        found = m.group(0)
        if found in self.table:
            written, spoken = found, self.table[found]
        else:
            low = found.lower()
            if low in self.lower_table:
                written, spoken = low, self.lower_table[low]
                if found.isupper() and len(found) > 1:
                    spoken = spoken.upper()
                elif found[:1].isupper():
                    spoken = spoken[:1].upper() + spoken[1:]
            else:
                spoken = self.folded.get(found, found).upper()
                written = next((w for w in self.table if w.upper() == found), found)
        self.used[written] += 1
        rest = m.string[m.end():]
        before = m.string[:m.start()].rstrip(" \"'\u201c\u2018(")
        if (not before or before[-1] in ".!?\n") and written[:1].isdigit():
            spoken = spoken[:1].upper() + spoken[1:]
        # "... and so on, etc. Then" keeps the full stop of the sentence.
        if (written.endswith(".") and not spoken.endswith(".") and not TITLE_ABBREVIATIONS.match(written)
                and re.match(r"[\"'\u201d\u2019)]*(?:\s*(?:\n|$)|\s+[\"'\u201c\u2018(]?[A-Z])", rest)):
            spoken += "."
        return spoken

    def __call__(self, text):
        return self.pattern.sub(self.replace, text) if self.pattern else text


def cmd_apply(args):
    folder = os.path.abspath(args.folder)
    if os.path.isfile(folder):
        folder = os.path.splitext(folder)[0] + "-prep"
    chapter_dir = os.path.join(folder, "chapters")
    table = os.path.abspath(args.replacements) if args.replacements else os.path.join(folder, "replacements.csv")
    if not os.path.isdir(chapter_dir) or not os.path.isfile(table):
        raise PrepError("Run scan first. I need %s and %s." % (chapter_dir, table))
    replacer = Replacer(read_replacements(table))
    out = os.path.join(folder, "chapters-spoken")
    os.makedirs(out, exist_ok=True)
    names = sorted(f for f in os.listdir(chapter_dir) if f.endswith(".txt"))
    for f in os.listdir(out):
        if re.match(r"^\d{2,}-[a-z0-9\-]+\.txt$", f):
            os.remove(os.path.join(out, f))
    for f in names:
        write_text(os.path.join(out, f), replacer(read_file_text(os.path.join(chapter_dir, f))))
    print("%s in %s, %s written to %s" % (plural(sum(replacer.used.values()), "replacement"),
                                          plural(len(replacer.used), "word"), plural(len(names), "chapter"), out))
    return 0


# --------------------------------------------------------------------------
# Check: compare the book text with a transcript of the audio
# --------------------------------------------------------------------------

def strip_accents(s):
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))


def parse_time(s):
    parts = s.strip().replace(",", ".").split(":")
    total = 0.0
    for p in parts:
        total = total * 60 + float(p)
    return total


def read_transcript(path):
    """Return [(word, start, end)], times in seconds or None."""
    if not os.path.isfile(path):
        raise PrepError("File not found: %s" % path)
    ext = os.path.splitext(path)[1].lower()
    text = read_file_text(path)
    words = []

    def spread(segment_text, start, end):
        found = segment_text.split()
        total = sum(len(w) + 1 for w in found) or 1
        done = 0
        for w in found:
            if start is None:
                words.append((w, None, None))
                continue
            length = max(end - start, 0) if end is not None else 0
            words.append((w, start + length * done / total, start + length * (done + len(w)) / total))
            done += len(w) + 1

    if ext == ".json":
        try:
            data = json.loads(text)
        except ValueError as e:
            raise PrepError("This JSON file cannot be read: %s" % e)
        segments = data.get("segments", data.get("chunks")) if isinstance(data, dict) else data
        if segments is None and isinstance(data, dict) and "words" in data:
            segments = [data]
        if segments is None and isinstance(data, dict) and "text" in data:
            segments = [{"text": data["text"]}]
        if not isinstance(segments, list):
            raise PrepError("I expected a list called segments in the JSON file.")
        for seg in segments:
            if not isinstance(seg, dict):
                continue
            stamp = seg.get("timestamp") or [None, None]
            start, end = seg.get("start", stamp[0]), seg.get("end", stamp[1])
            if seg.get("words"):
                raw = [str(w.get("word", w.get("text", ""))) for w in seg["words"]]
                # Whisper marks a new word with a leading space. A piece such
                # as ",000" or "-fitters" without one belongs to the word before.
                spaced = sum(r.startswith(" ") for r in raw) * 2 > len(raw)
                for index, (w, piece_text) in enumerate(zip(seg["words"], raw)):
                    begin, stop = w.get("start", start), w.get("end")
                    if spaced and index and words and re.match(r"[,.\-'\u2019%]\w|%", piece_text):
                        words[-1] = (words[-1][0] + piece_text.strip(), words[-1][1], stop)
                        continue
                    for piece in piece_text.split():
                        words.append((piece, begin, stop))
            else:
                spread(str(seg.get("text", "")), start, end)
    elif ext in (".srt", ".vtt"):
        cue = re.compile(r"((?:\d+:)?\d{1,2}:\d{2}[.,]\d{1,3})\s*-->\s*((?:\d+:)?\d{1,2}:\d{2}[.,]\d{1,3})")
        previous = ""
        for block in re.split(r"\n\s*\n", text):
            lines = block.strip().split("\n")
            for i, line in enumerate(lines):
                m = cue.search(line)
                if m:
                    body = " ".join(lines[i + 1:])
                    body = html.unescape(re.sub(r"<[^>]*>|\{\\[^}]*\}", "", body)).strip()
                    # Rolling captions repeat the previous line.
                    if ext == ".vtt" and previous and body.startswith(previous + " "):
                        spread(body[len(previous):], parse_time(m.group(1)), parse_time(m.group(2)))
                    elif not (ext == ".vtt" and body == previous):
                        spread(body, parse_time(m.group(1)), parse_time(m.group(2)))
                    previous = body
                    break
    else:
        spread(text, None, None)
    if not words:
        raise PrepError("No words were found in the transcript %s." % os.path.basename(path))
    return words


SPELLING = {"mr": "mister", "mrs": "missus", "dr": "doctor", "st": "saint", "mt": "mount", "prof": "professor",
            "capt": "captain", "col": "colonel", "lt": "lieutenant", "sgt": "sergeant", "rev": "reverend",
            "etc": "et cetera", "okay": "ok", "grey": "gray", "toward": "towards", "till": "until",
            "amongst": "among", "whilst": "while", "o'clock": "oclock", "vs": "versus", "no.": "number",
            "shew": "show", "shewn": "shown", "shewed": "showed", "connexion": "connection", "jr": "junior",
            "theater": "theatre", "ft": "feet", "gray's": "grays", "cannot": "can not", "alright": "all right"}


def spelling(word):
    """One spelling for British and American forms. Both sides get the same."""
    if len(word) > 4:
        word = re.sub(r"our(?=$|s$|ed$|ing$|able|ite|ful)", "or", word)
        word = re.sub(r"is(?=e$|es$|ed$|er$|ers$|ing$|ation)", "iz", word)
        word = re.sub(r"ys(?=e$|ed$|ing$)", "yz", word)
        word = re.sub(r"(?<=[bt])re(?=$|s$)", "er", word)
        word = re.sub(r"ll(?=ed$|ing$|er$)", "l", word)
        word = re.sub(r"ence$", "ense", word) if word in ("defence", "offence", "licence", "pretence") else word
    return word


def expand_numbers(text):
    """Write every number, sum of money, time and date the way it is said."""

    def money(m):
        one, many, cent, cents = CURRENCY[m.group(1)]
        value = m.group(2)
        if m.group(4):
            return "%s %s %s" % (number_to_speech(value + ("." + m.group(3) if m.group(3) else "")), m.group(4), many)
        n = int(value.replace(",", ""))
        out = "%s %s" % (num_words(n), one if n == 1 else many)
        if m.group(3) and int(m.group(3)) and cent:
            out += " and %s %s" % (num_words(int(m.group(3))), cent if int(m.group(3)) == 1 else cents)
        return out

    def number(m):
        raw = m.group(0)
        if len(raw) == 4 and raw.isdigit() and 1100 <= int(raw) <= 2099:
            return year_words(int(raw))
        return number_to_speech(raw)

    def romans(m):
        return "%s %s" % (m.group(1), num_words(roman_value(m.group(2))))

    for sign, words in (("\u00bd", " and a half "), ("\u00bc", " and a quarter "), ("\u00be", " and three quarters ")):
        text = text.replace(sign, words)
    text = re.sub(r"\b([Pp]er) cent\b", r"\1cent", text)
    text = re.sub(r"([$\u00a3\u20ac])\s?(\d{1,3}(?:,\d{3})+|\d{1,12})(?:\.(\d{2}))?(?:\s(hundred|thousand|million|billion))?", money, text)
    text = re.sub(r"\b(Chapter|CHAPTER|Book|BOOK|Part|PART|Act|Scene|Volume)\s+([IVXLC]+)\b", romans, text)
    text = re.sub(r"\b([A-Z][a-z]{3,})\s+([IVX]{2,})\b",
                  lambda m: "%s the %s" % (m.group(1), ordinal_words(roman_value(m.group(2)))), text)
    text = re.sub(r"^(\s*)([IVXLC]{2,7})\.", lambda m: m.group(1) + num_words(roman_value(m.group(2))) + ".", text, flags=re.M)
    text = re.sub(r"(\d{1,2}):00\b", r"\1 oclock", text)
    text = re.sub(r"(\d{1,2}):0(\d)\b", r"\1 oh \2", text)
    text = re.sub(r"(?<![\w.,])(\d{1,12})(?:st|nd|rd|th)\b", lambda m: ordinal_words(int(m.group(1))), text)
    text = re.sub(r"(1[1-9]\d0|20\d0)s\b", lambda m: re.sub(r"y$", "ie", year_words(int(m.group(1)))) + "s", text)
    text = re.sub(r"\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+(?:\.\d+)?", number, text)
    text = re.sub(r"&c\b\.?", " et cetera ", text).replace("&", " and ").replace("%", " percent ")
    return text


def tokens_of(word_text):
    """Normalised tokens for one stretch of text."""
    t = expand_numbers(word_text)
    t = strip_accents(t.lower().replace("\u2019", "'").replace("\u00e6", "ae").replace("\u0153", "oe"))
    out = []
    for w in re.findall(r"[a-z0-9]+(?:'[a-z]+)*", t):
        w = SPELLING.get(w, w)
        for piece in w.split():
            out.append(spelling(piece.replace("'", "")))
    return out


class Side:
    """Tokens with a link back to what was really written."""

    def __init__(self):
        self.tokens, self.source = [], []
        self.words, self.extra = [], []

    def add(self, shown, extra, tokens):
        index = len(self.words)
        self.words.append(shown)
        self.extra.append(extra)
        for t in tokens:
            self.tokens.append(t)
            self.source.append(index)

    def drop_number_and(self):
        """"a hundred and five" and "105" must match."""
        big = {"hundred", "thousand", "million"}
        keep = [i for i, t in enumerate(self.tokens)
                if not (t == "and" and i and self.tokens[i - 1] in big)]
        self.tokens = [self.tokens[i] for i in keep]
        self.source = [self.source[i] for i in keep]
        return self

    def phrase(self, a, b):
        if a >= b:
            return ""
        return " ".join(self.words[self.source[a]:self.source[b - 1] + 1])

    def time(self, i):
        span = self.span(i)
        return span[0] if span else None

    def span(self, i):
        """(start, end) of the word behind token i, or None."""
        if not self.tokens:
            return None
        return self.extra[self.source[min(max(i, 0), len(self.tokens) - 1)]]


def spoken_roman(chunk, before):
    """Both sides: "Louis XIII" or a lone "III" as they would be spoken."""
    bare = chunk.strip(".,;:!?\"'\u201c\u201d\u2019()[]")
    if len(bare) < 2 or not UPPER_ROMAN.match(bare):
        return chunk
    ruler = len(before) > 3 and before.isalpha() and before[0].isupper() and before[1:].islower()
    value = roman_value(bare)
    return "the " + ordinal_words(value) if ruler else num_words(value)


def reference_side(text):
    side = Side()
    text, _ = strip_italics(text)
    for p in re.split(r"\n\s*\n", text):
        p = " ".join(p.split())
        if not p or LONE_PUNCT.match(p) or SCENE_BREAK.match(p):
            continue
        # Expand on whole paragraphs, so "Chapter IV" and "$5" are seen whole.
        expanded = expand_numbers(p)
        source = expanded if expanded != p else p
        before = ""
        for chunk in source.replace("\u2014", " ").replace("--", " ").split():
            side.add(chunk, None, tokens_of(spoken_roman(chunk, before)))
            before = chunk
    return side.drop_number_and()


def transcript_side(words):
    side = Side()
    # Join first, so "$ 5" style splits and "Chapter IV" expand the same way.
    words = list(words)
    for i in range(len(words) - 1):
        word = words[i][0]
        following = words[i + 1][0]
        # "$ 5" and "chapter iv" belong together.
        if word in ("$", "\u00a3", "\u20ac"):
            words[i], words[i + 1] = (word + following,) + words[i][1:], ("",) + words[i + 1][1:]
        elif word.lower() in ("chapter", "book", "part") and re.match(r"^[ivxl]+\b", following, re.I):
            bare = re.match(r"^[ivxl]+", following, re.I).group(0).upper()
            if UPPER_ROMAN.match(bare):
                words[i + 1] = (num_words(roman_value(bare)),) + words[i + 1][1:]
    words = [(spoken_roman(w[0], words[i - 1][0] if i else ""), w[1], w[2] if len(w) > 2 else w[1])
             for i, w in enumerate(words)]
    for word, start, end in words:
        times = None if start is None else (start, start if end is None else end)
        for chunk in word.replace("\u2014", " ").replace("--", " ").split():
            side.add(chunk, times, tokens_of(chunk))
    return side.drop_number_and()


def longest_increasing(pairs):
    """pairs sorted by first value; keep the longest run where the second rises."""
    tails, tail_index, back = [], [], []
    for i, (_, j) in enumerate(pairs):
        k = bisect.bisect_left(tails, j)
        back.append(tail_index[k - 1] if k else -1)
        if k == len(tails):
            tails.append(j)
            tail_index.append(i)
        else:
            tails[k] = j
            tail_index[k] = i
    out = []
    i = tail_index[-1] if tail_index else -1
    while i >= 0:
        out.append(pairs[i])
        i = back[i]
    return out[::-1]


def align(a, b, n=5):
    """Opcodes like difflib, for long texts: fix unique n-grams first, then
    compare the short pieces in between."""
    def grams(seq):
        found = {}
        for i in range(len(seq) - n + 1):
            found.setdefault(tuple(seq[i:i + n]), []).append(i)
        return found

    ga, gb = grams(a), grams(b)
    pairs = []
    for g, places in ga.items():
        if len(places) == 1 and g in gb and len(gb[g]) <= 3:
            # Descending order keeps one copy of a repeated passage.
            for j in sorted(gb[g], reverse=True):
                pairs.append((places[0], j))
    pairs.sort(key=lambda p: (p[0], -p[1]))
    chain = longest_increasing(pairs)
    anchors = []
    ai = bj = 0
    for i, j in chain:
        if i >= ai and j >= bj:
            anchors.append((i, j, n))
            ai, bj = i + n, j + n
        elif anchors and i - j == anchors[-1][0] - anchors[-1][1] and i < ai and i + n > ai:
            x, y, size = anchors[-1]
            anchors[-1] = (x, y, i + n - x)
            ai, bj = x + anchors[-1][2], y + anchors[-1][2]
    codes = []

    def emit(tag, i1, i2, j1, j2):
        if i1 == i2 and j1 == j2:
            return
        if codes and codes[-1][0] == tag == "equal":
            codes[-1] = (tag, codes[-1][1], i2, codes[-1][3], j2)
        else:
            codes.append((tag, i1, i2, j1, j2))

    def between(i1, i2, j1, j2):
        if i1 == i2:
            emit("insert", i1, i2, j1, j2)
        elif j1 == j2:
            emit("delete", i1, i2, j1, j2)
        else:
            sm = difflib.SequenceMatcher(None, a[i1:i2], b[j1:j2], autojunk=False)
            for tag, x1, x2, y1, y2 in sm.get_opcodes():
                emit(tag, i1 + x1, i1 + x2, j1 + y1, j1 + y2)

    ai = bj = 0
    for i, j, size in anchors:
        between(ai, i, bj, j)
        emit("equal", i, i + size, j, j + size)
        ai, bj = i + size, j + size
    between(ai, len(a), bj, len(b))
    return codes


def similar(a, b):
    return difflib.SequenceMatcher(None, a, b, autojunk=False).ratio()


def found_in(needle, haystack, min_len=4):
    """Position in haystack of a passage that is nearly the same as needle."""
    if len(needle) < min_len:
        return -1
    sm = difflib.SequenceMatcher(None, haystack, needle, autojunk=False)
    blocks = [bl for bl in sm.get_matching_blocks() if bl.size]
    if not blocks:
        return -1
    best = max(blocks, key=lambda bl: bl.size)
    start = max(best.a - best.b, 0)
    window = haystack[start:start + len(needle) + 2]
    matched = sum(bl.size for bl in difflib.SequenceMatcher(None, window, needle, autojunk=False).get_matching_blocks())
    return start if matched >= 0.75 * len(needle) else -1


def sound_word(word):
    """A rough English sound key for one word, before vowels are merged."""
    w = strip_accents(word.lower().replace("\u00e6", "e").replace("\u0153", "e"))
    w = re.sub(r"[^a-z]", "", w)
    for pattern, new in (
            (r"^mc", "mak"), (r"^[kgp]n", "n"), (r"^wr", "r"), (r"^ps", "s"), (r"alk", "ak"), (r"olm", "om"),
            (r"^draugh", "draf"), (r"laugh", "laf"), (r"^gh", "g"), (r"gh", ""), (r"ph", "f"),
            (r"tch|ch", "C"), (r"sh", "S"), (r"th", "0"), (r"sc(?=[eiy])", "s"),
            (r"(?:cti|xi)(?=[aou])", "kS"), (r"(?:ti|ci)(?=[aou])", "S"),
            (r"ck", "k"), (r"que(?=s?$)", "k"), (r"qu", "kw"), (r"q", "k"), (r"x", "ks"),
            (r"c(?=[eiy])", "s"), (r"c", "k"), (r"d?g(?=[eiy])", "j"), (r"mb$", "m"), (r"bt", "t"), (r"z", "s"),
            (r"^su(?=[aeio])", "sw"), (r"(?<=..)e(?=(?:ly|ment|ness|ful)$)", ""),
            (r"(?<=[skpf])ed$", "t"), (r"(?<=[mnlrvdb])es$", "s"), (r"(?<=..[^aeiouy])e$", "")):
        w = re.sub(pattern, new, w)
    return w


def sound_keys(tokens):
    """Two keys for some words: with and without the r that British speakers
    do not say."""
    w = "".join(sound_word(t) for t in tokens)
    w = re.sub(r"(?<=.)[wh](?![aeiouy])|(?<=[^SC0])h", "", w)
    w = re.sub(r"[aeiouy]+", "a", w)
    w = re.sub(r"(.)\1+", r"\1", w)
    w = re.sub(r"(?<=a)[dt](?=a)", "D", w)
    w = re.sub(r"n[dt](?=s)", "n", w)
    return w, re.sub(r"(?<=a)r(?!a)", "", w)


CONTRACTIONS = {"im": "i am", "youre": "you are", "theyre": "they are", "ive": "i have", "youve": "you have",
                "weve": "we have", "theyve": "they have", "youll": "you will", "theyll": "they will",
                "dont": "do not", "doesnt": "does not", "didnt": "did not", "isnt": "is not", "arent": "are not",
                "wasnt": "was not", "werent": "were not", "hasnt": "has not", "havent": "have not",
                "hadnt": "had not", "wont": "will not", "wouldnt": "would not", "couldnt": "could not",
                "shouldnt": "should not", "cant": "can not", "ill": "i will", "its": "it is", "thats": "that is",
                "theres": "there is", "hes": "he is", "shes": "she is", "whats": "what is", "lets": "let us"}

# How a recogniser may write the name of a single letter.
LETTER_NAMES = dict((pair.split(":")[0], pair.split(":")[1].split(",")) for pair in (
    "a:ay,eh b:be,bee c:see,sea d:dee e:ee f:ef,eff g:gee,jee h:aitch,haitch,hey,age i:eye j:jay k:kay "
    "l:el,ell m:em n:en o:oh p:pee,pea q:cue,queue r:are,ar s:es,ess t:tea,tee u:you v:vee w:doubleu x:ex "
    "y:why z:zee,zed").split())
NEGATIONS = {"not", "no", "never"}


def sounds_same(a, b):
    """Would these two runs of words sound alike when read aloud?"""
    if not a or not b:
        return False

    def expand(tokens):
        return " ".join(CONTRACTIONS.get(t, t) for t in tokens).split()

    ea, eb = expand(a), expand(b)
    if "".join(ea) == "".join(eb):
        return True
    if sum(t in NEGATIONS for t in ea) != sum(t in NEGATIONS for t in eb):
        return False
    if len(a) == len(b) and all(len(x) == 1 and x.isalpha() for x in a):
        return all(y == x or y in LETTER_NAMES.get(x, ()) for x, y in zip(a, b))
    if any(t.isdigit() for t in a + b) or len(a) > 6 or len(b) > 8:
        return False
    for x in sound_keys(a):
        for y in sound_keys(b):
            if x == y and x:
                return True
            # One sound more or less, only in long words. A changed sound
            # ("Watson", "Wilson") is never forgiven.
            short, long_ = sorted((x, y), key=len)
            if len(short) >= 6 and len(long_) == len(short) + 1 and any(
                    long_[:i] + long_[i + 1:] == short for i in range(len(long_))):
                return True
    return False


class Finding:
    def __init__(self, kind, time, book, heard, position):
        self.kind, self.time, self.book, self.heard, self.position = kind, time, book, heard, position
        self.before = self.after = ""
        self.note = ""


FINDING_LABELS = OrderedDict([
    ("skipped", "Skipped passages"), ("repeated", "Repeated passages"), ("name", "Names heard differently"),
    ("extra", "Extra words"), ("changed", "Words heard differently"),
    ("missed", "The recogniser probably missed this"), ("same", "Spelled differently, sounds the same"),
    ("small", "Small differences"), ("framing", "Spoken opening and closing lines"),
])
PLACES = ("skipped", "repeated", "name", "extra", "changed")


def book_names(ref):
    """Capitalised words that are not at the start of a sentence."""
    lower, mid = set(), set()
    previous = "."
    for w in ref.words:
        core = w.strip("\"'\u201c\u201d\u2018\u2019()[],.;:!?")
        core = re.sub(r"['\u2019]s$", "", core)
        if core[:1].islower():
            lower.update(tokens_of(core))
        elif core[:1].isupper() and not core.isupper():
            opening = previous[-1:] in ".!?:" or w[:1] in "\"\u201c\u2018'"
            if not opening and core.lower() not in KNOWN_CAPS:
                mid.update(tokens_of(core))
        previous = w.rstrip("\"'\u201d\u2019)")
    return mid - lower


def merge_codes(codes):
    """Join neighbouring differences into one."""
    out = []
    for code in codes:
        if out and code[0] != "equal" and out[-1][0] != "equal":
            last = out[-1]
            i2, j2 = code[2], code[4]
            tag = "insert" if i2 == last[1] else "delete" if j2 == last[3] else "replace"
            out[-1] = (tag, last[1], i2, last[3], j2)
        else:
            out.append(code)
    return out


def words_per_second(hyp):
    times = [t for t in hyp.extra if t]
    if len(times) < 20:
        return None
    length = max(t[1] for t in times) - times[0][0]
    return len(times) / length if length > 0 else None


def longest_pause(hyp, j1, j2, around=6):
    """The longest silence in the transcript at or near a place. A recogniser
    may put a few words on the wrong side of the hole, so look around."""
    if not hyp.tokens:
        return None
    last = len(hyp.tokens) - 1
    first_word = hyp.source[min(j1, last)] - around
    end_word = hyp.source[min(max(j2 - 1, j1), last)] + around + 1
    times = [t for t in hyp.extra[max(first_word, 0):end_word] if t]
    if first_word < 0:
        times.insert(0, (0.0, 0.0))
    if len(times) < 2:
        return None
    return max(after[0] - before[1] for before, after in zip(times, times[1:]))


def compare(reference_text, transcript_words):
    ref = reference_side(reference_text)
    hyp = transcript_side(transcript_words)
    if not ref.tokens:
        raise PrepError("The chapter text is empty.")
    names = book_names(ref)
    names |= {n + "s" for n in names}
    codes = merge_codes(align(ref.tokens, hyp.tokens))
    rate = words_per_second(hyp)
    findings = []

    def add(kind, i1, i2, j1, j2):
        f = Finding(kind, hyp.time(j1 if j1 < j2 else j1 - 1), ref.phrase(i1, i2), hyp.phrase(j1, j2), i1)
        a = ref.source[min(i1, len(ref.tokens) - 1)]
        b = ref.source[min(max(i2 - 1, i1), len(ref.tokens) - 1)]
        f.before = " ".join(ref.words[max(0, a - 8):a if i1 < len(ref.tokens) else a + 1])
        f.after = " ".join(ref.words[b + 1 if i2 > i1 else a:(b + 1 if i2 > i1 else a) + 8])
        findings.append(f)
        return f

    def skipped(i1, i2, j1, j2):
        """A real skip leaves no hole in the time. Lost recognition does."""
        gap = longest_pause(hyp, j1, j2)
        lost = (i2 - i1) - (j2 - j1)
        if gap is not None and rate and lost > 0 and gap >= max(0.7 * lost / rate + 0.8, 1.5):
            f = add("missed", i1, i2, j1, j2)
            f.time = hyp.time(j1 - 1) if j1 else 0.0
            f.note = "About %d seconds here have no words in the transcript, long enough to say this text." % round(gap)
        else:
            add("skipped", i1, i2, j1, j2)

    def inserted(i1, j1, j2):
        piece = hyp.tokens[j1:j2]
        if (j1 == 0 or j2 == len(hyp.tokens)) and len(piece) <= 25:
            add("framing", i1, i1, j1, j2)
            return
        span = len(piece) + 40
        start = max(0, i1 - span * 2)
        at = found_in(piece, ref.tokens[start:i1 + span])
        if at >= 0:
            start += at
        elif (len(piece) >= 4 and similar(piece, hyp.tokens[max(0, j1 - len(piece)):j1]) >= 0.75
              or found_in(piece, hyp.tokens[max(0, j1 - span):j1]) >= 0
              or found_in(piece, hyp.tokens[j2:j2 + span]) >= 0):
            # Heard twice, although it was written down a little differently
            # from the book both times.
            at, start = 0, max(0, i1 - len(piece))
        if at >= 0:
            add("repeated", start, min(start + len(piece), len(ref.tokens)), j1, j2)
        else:
            # A single added word is mostly the recogniser.
            add("extra" if len(piece) >= 2 else "small", i1, i1, j1, j2)

    matched = 0
    for tag, i1, i2, j1, j2 in codes:
        a, b = ref.tokens[i1:i2], hyp.tokens[j1:j2]
        if tag == "equal":
            matched += i2 - i1
        elif tag == "delete":
            if len(a) >= 3:
                skipped(i1, i2, j1, j1)
            elif any(t in names for t in a):
                add("name", i1, i2, j1, j1)
            else:
                # One or two lost words are mostly the recogniser. A lost
                # "not" changes the meaning, so that one is always shown.
                add("changed" if any(t in NEGATIONS for t in a) else "small", i1, i2, j1, j1)
        elif tag == "insert":
            inserted(i1, j1, j2)
        elif "".join(a) == "".join(b):
            matched += len(a)
        elif sounds_same(a, b):
            matched += len(a)
            add("same", i1, i2, j1, j2)
        elif (j1 == 0 or j2 == len(hyp.tokens)) and len(a) <= 2 and len(b) <= 25:
            add("framing", i1, i2, j1, j2)
        elif len(a) >= len(b) + 4:
            # Part of this stretch was not read.
            longest = difflib.SequenceMatcher(None, a, b, autojunk=False).find_longest_match(0, len(a), 0, len(b))
            skipped(i1, i2, j1, j2)
            if len(b) >= 4 and not longest.size:
                inserted(i2, j1, j2)
        elif len(b) >= len(a) + 4:
            inserted(i1, j1, j2)
        else:
            joined_a, joined_b = "".join(a), "".join(b)
            if any(t in names for t in a):
                add("name", i1, i2, j1, j2)
            elif similar(joined_a, joined_b) >= 0.8 or max(len(joined_a), len(joined_b)) <= 3:
                add("small", i1, i2, j1, j2)
            else:
                add("changed", i1, i2, j1, j2)
    return findings, matched / len(ref.tokens), len(ref.tokens), len(hyp.tokens)


def plain_form(phrase):
    """"Windibank!" and "Windibank's" are one name."""
    p = phrase.strip(" .,;:!?\"'\u201c\u201d\u2018\u2019()-").lower()
    return re.sub(r"['\u2019]s$", "", p)


def rows_of(findings, kind):
    """The findings of one kind. Names and sound-alikes get one row per name."""
    group = [f for f in findings if f.kind == kind]
    if kind not in ("name", "same"):
        return [[f] for f in group]
    rows = OrderedDict()
    for f in group:
        rows.setdefault(plain_form(f.book), []).append(f)
    return list(rows.values())


def places(findings):
    return sum(len(rows_of(findings, k)) for k in PLACES)


def timecode(seconds):
    if seconds is None:
        return "no time code"
    s = int(seconds)
    return "%d:%02d:%02d" % (s // 3600, s // 60 % 60, s % 60)


def shorten(text):
    return text if len(text) <= 500 else text[:240] + " \u2026 " + text[-240:]


def heard_forms(row):
    forms = OrderedDict()
    for f in row:
        key = plain_form(f.heard)
        forms.setdefault(key, f.heard.strip(" .,;:!?\"'\u201c\u201d\u2018\u2019") or "nothing")
    return ", ".join(forms.values())


def time_list(row):
    return ", ".join(timecode(f.time) for f in row)


def finding_html(kind, row):
    f = row[0]
    head = timecode(f.time)
    out = []
    if kind in ("name", "same"):
        head = plain_name(f.book)
        out.append("<p class=\"meta\">%s \u00b7 %s</p>" % (plural(len(row), "time"), esc(time_list(row))))
    out.insert(0, "<li><p><span class=\"word\">%s</span></p>" % esc(head))
    out.append("<q>%s <mark>%s</mark> %s</q>" % (esc(f.before), esc(shorten(f.book)), esc(f.after)))
    heard = esc(shorten(f.heard))
    if kind in ("skipped", "missed"):
        out.append("<p>The marked words were not heard%s</p>" % (": instead <del>%s</del>" % heard if heard else "."))
    elif kind == "extra":
        out.append("<p>Heard here, not in the book: <span class=\"say\">%s</span></p>" % heard)
    elif kind == "repeated":
        out.append("<p>Heard again: <span class=\"say\">%s</span></p>" % heard)
    else:
        out.append("<p>Heard: <span class=\"say\">%s</span></p>" % esc(heard_forms(row)))
    if f.note:
        out.append("<p class=\"meta\">%s</p>" % esc(f.note))
    out.append("</li>")
    return "".join(out)


def plain_name(phrase):
    p = phrase.strip(" .,;:!?\"'\u201c\u201d\u2018\u2019()-")
    return re.sub(r"['\u2019]s$", "", p) or phrase


def check_html(title, findings, share, ref_count, hyp_count):
    body = ["<h1>%s</h1>" % esc(title),
            "<p>%d%% of the book's words were found in the audio transcript (%s words in the text, %s in the transcript).</p>"
            % (int(share * 100), format(ref_count, ","), format(hyp_count, ",")),
            "<p><b>A speech recognition mistake can look like a narration mistake.</b> "
            "Listen at the time code before you change anything.</p>"]
    total = places(findings)
    body.append("<p>%s to listen to.</p>" % plural(total, "place") if total else "<p>No differences to listen to were found.</p>")
    for kind, label in FINDING_LABELS.items():
        rows = rows_of(findings, kind)
        if not rows:
            continue
        if kind == "framing":
            body.append("<p class=\"meta\">%s: %s</p>" % (esc(label), esc("; ".join(
                "%s \u201c%s\u201d" % (timecode(r[0].time), shorten(r[0].heard)) for r in rows))))
            continue
        opening = "" if kind in ("same", "small") else " open"
        body.append("<details%s><summary>%s (%d)</summary><ul>" % (opening, esc(label), len(rows)))
        body += [finding_html(kind, row) for row in rows]
        body.append("</ul></details>")
    return page("Audio check: " + title, "\n".join(body))


def cmd_check(args):
    chapter = os.path.abspath(args.chapter)
    if os.path.splitext(chapter)[1].lower() in (".epub", ".docx", ".md", ".markdown"):
        chapters, _ = load_book(chapter)
        text = "\n\n".join(p for c in chapters for p in c["paras"])
    else:
        if not os.path.isfile(chapter):
            raise PrepError("File not found: %s" % chapter)
        text = read_file_text(chapter)
    findings, share, ref_count, hyp_count = compare(text, read_transcript(args.transcript))
    base = os.path.splitext(os.path.abspath(args.transcript))[0]
    out = os.path.abspath(args.out) if args.out else base + "-check.html"
    if not out.lower().endswith(".html"):
        out += ".html"
    for source in (chapter, os.path.abspath(args.transcript)):
        if os.path.normcase(out) == os.path.normcase(source):
            raise PrepError("--out would overwrite an input file.")
    write_text(out, check_html(os.path.splitext(os.path.basename(chapter))[0], findings, share, ref_count, hyp_count))
    table = []
    for kind, label in FINDING_LABELS.items():
        for row in rows_of(findings, kind):
            table.append((time_list(row), label, len(row), row[0].book, heard_forms(row), row[0].note))
    write_csv(out[:-5] + ".csv", ["time", "kind", "count", "book", "heard", "note"], table)
    print("%s to listen to." % plural(places(findings), "place"))
    counts = [(label, len(rows_of(findings, k))) for k, label in FINDING_LABELS.items()]
    if any(n for _, n in counts):
        print(", ".join("%s: %d" % (label, n) for label, n in counts if n))
    if share < 0.5:
        print("Less than half of the text was found. Is this the transcript of this chapter?")
    print("Open %s" % out)
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="audiobook_prep.py",
        description="Find the words an AI narrator will likely get wrong, then check the finished audio.")
    parser.add_argument("--version", action="version", version=__version__)
    sub = parser.add_subparsers(dest="command")
    p = sub.add_parser("scan", help="make clean chapters and a report of risky words")
    p.add_argument("book", help=".epub, .docx, .txt or .md")
    p.add_argument("--out", help="output folder (default: <book>-prep next to the book)")
    p.set_defaults(run=cmd_scan)
    p = sub.add_parser("apply", help="write chapter copies with your replacements")
    p.add_argument("folder", help="the <book>-prep folder")
    p.add_argument("--replacements", help="another replacements.csv")
    p.set_defaults(run=cmd_apply)
    p = sub.add_parser("check", help="compare a chapter with a transcript of its audio")
    p.add_argument("chapter", help="chapter text file")
    p.add_argument("transcript", help=".srt, .vtt, .txt or .json")
    p.add_argument("--out", help="report file (default: <transcript>-check.html)")
    p.set_defaults(run=cmd_check)
    args = parser.parse_args(argv)
    if not args.command:
        parser.print_help()
        return 2
    try:
        return args.run(args)
    except PrepError as e:
        print("Error: %s" % e, file=sys.stderr)
    except OSError as e:
        print("Error: %s: %s" % (e.strerror, e.filename), file=sys.stderr)
    return 1


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(errors="replace")
        except (AttributeError, ValueError):
            pass
    sys.exit(main())
