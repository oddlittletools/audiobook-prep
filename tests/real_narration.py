"""Plant errors into real speech recogniser output (.json with word times).

Needs tests/books-local/real/S03.json and S05.json and the Sherlock chapters;
these files are not part of the project. Used by run_tests.py.
"""
import copy
import glob
import json
import os
import random
import re
import tempfile

import audiobook_prep as ap

HERE = os.path.dirname(os.path.abspath(__file__))
REAL = os.path.join(HERE, "books-local", "real")
BOOK = os.path.join(HERE, "books-local", "sherlock.epub")
# file name: chapter number in the book
CHAPTERS = {"S03.json": 3, "S05.json": 5}
OTHER_NAMES = ["Barnaby", "Gertrude", "Kowalski", "Montgomery", "Priscilla", "Featherstone", "Abernathy"]


def available():
    return os.path.isfile(BOOK) and all(os.path.isfile(os.path.join(REAL, f)) for f in CHAPTERS)


def load(name):
    chapters = ap.load_book(BOOK)[0]
    text = "\n\n".join(chapters[CHAPTERS[name] - 1]["paras"])
    with open(os.path.join(REAL, name), encoding="utf-8") as f:
        words = [w for s in json.load(f)["segments"] for w in s["words"]]
    return text, words


def run(text, words):
    fd, path = tempfile.mkstemp(suffix=".json")
    os.close(fd)
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump({"segments": [{"start": words[0]["start"], "end": words[-1]["end"], "words": words}]}, f)
        return ap.compare(text, ap.read_transcript(path))[0]
    finally:
        os.remove(path)


def sentences(words):
    """(first, last + 1) of spoken sentences of 6 to 30 words."""
    out, start = [], 0
    for i, w in enumerate(words):
        if re.search(r"[.?!][\"'\u201d\u2019]?$", w["word"].strip()) and not re.match(r"\s*(?:Mr|Mrs|Dr|St)\.$", w["word"]):
            if 6 <= i + 1 - start <= 30 and start > 40 and i < len(words) - 40:
                out.append((start, i + 1))
            start = i + 1
    return out


def shifted(words, seconds):
    return [dict(w, start=w["start"] + seconds, end=w["end"] + seconds) for w in words]


def skip(words, a, b):
    """Cut a sentence out as if it was never spoken: the later times move up."""
    return words[:a] + shifted(words[b:], words[a]["start"] - words[b]["start"])


def repeat(words, a, b):
    length = words[b]["start"] - words[a]["start"]
    return words[:b] + shifted(words[a:b], length) + shifted(words[b:], length)


def tokens(phrase):
    return set(ap.transcript_side([(w, None) for w in phrase.split()]).tokens)


def covers(found, planted):
    want = tokens(planted)
    return len(want & tokens(found)) >= 0.7 * len(want)


def evaluate(name, per_kind=10, seed=7):
    """Return {kind: (found, planted)}, extras, and the untouched findings."""
    text, words = load(name)
    untouched = run(text, words)
    rng = random.Random(seed)
    result, lost_to_recogniser = {}, 0
    spoken = sentences(words)
    for kind in ("skipped", "repeated"):
        found = 0
        for a, b in rng.sample(spoken, per_kind):
            planted = "".join(w["word"] for w in words[a:b])
            changed = skip(words, a, b) if kind == "skipped" else repeat(words, a, b)
            findings = run(text, changed)
            if kind == "skipped":
                if any(f.kind == "skipped" and covers(f.book, planted) for f in findings):
                    found += 1
                elif any(f.kind == "missed" and covers(f.book, planted) for f in findings):
                    lost_to_recogniser += 1
            elif any(f.kind == "repeated" and covers(f.heard, planted) for f in findings):
                found += 1
        result[kind] = (found, per_kind)
    names = ap.book_names(ap.reference_side(text))
    spots = []
    for i in range(40, len(words) - 40):
        core = re.sub(r"^\W+|['\u2019]s\b|\W+$", "", words[i]["word"].strip())
        if core[:1].isupper() and len(core) > 3 and core.lower() in names:
            spots.append((i, core))
    found = 0
    for i, core in rng.sample(spots, per_kind):
        changed = copy.copy(words)
        changed[i] = dict(words[i], word=words[i]["word"].replace(core, rng.choice(OTHER_NAMES)))
        at = words[i]["start"]
        if any(f.kind == "name" and abs(f.time - at) < 2 for f in run(text, changed)):
            found += 1
    result["name"] = (found, per_kind)
    return result, lost_to_recogniser, untouched
