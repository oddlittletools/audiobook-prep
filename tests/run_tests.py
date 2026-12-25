#!/usr/bin/env python3
"""python tests/run_tests.py"""
import contextlib
import io
import os
import random
import re
import shutil
import sys
import tempfile
import unittest
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(1, HERE)
import audiobook_prep as ap  # noqa: E402
import real_narration  # noqa: E402

FIXTURES = os.path.join(HERE, "fixtures")
BOOKS = os.path.join(HERE, "books-local")


def fixture(name):
    return os.path.join(FIXTURES, name)


def quiet(*args):
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return ap.main(list(args))


def read(path):
    return ap.read_file_text(path)


def make_epub(path):
    with zipfile.ZipFile(path, "w") as z:
        z.writestr("mimetype", "application/epub+zip")
        z.writestr("META-INF/container.xml", '<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="OPS/book.opf"/></rootfiles></container>')
        z.writestr("OPS/book.opf", '<?xml version="1.0"?><package xmlns="http://www.idpf.org/2007/opf"><manifest>'
                   '<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>'
                   '<item id="two" href="b.xhtml" media-type="application/xhtml+xml"/>'
                   '<item id="one" href="a%20one.xhtml" media-type="application/xhtml+xml"/></manifest>'
                   '<spine><itemref idref="nav"/><itemref idref="one"/><itemref idref="two"/></spine></package>')
        z.writestr("OPS/nav.xhtml", "<html><body><nav><p>Contents list</p></nav></body></html>")
        z.writestr("OPS/a one.xhtml", read(fixture("chapter.xhtml")))
        z.writestr("OPS/b.xhtml", "<html><body><h2>Chapter Two</h2><p>" + "The tide came in slowly. " * 20 + "</p></body></html>")


def make_docx(path):
    ns = 'xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"'

    def p(text, style=None, extra=""):
        props = '<w:pPr><w:pStyle w:val="%s"/></w:pPr>' % style if style else ""
        return "<w:p>%s<w:r><w:t xml:space=\"preserve\">%s</w:t></w:r>%s</w:p>" % (props, text, extra)

    note = '<w:r><w:rPr><w:vertAlign w:val="superscript"/></w:rPr><w:t>7</w:t></w:r>'
    body = (p("The Harbour", "Heading1") + p("Ines counted the boats.", extra=note) + p("word " * 70)
            + p("The Night", "Heading1") + p("Then Ines went home. " * 20))
    with zipfile.ZipFile(path, "w") as z:
        z.writestr("word/document.xml", "<w:document %s><w:body>%s</w:body></w:document>" % (ns, body))


class Reading(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.tmp)

    def test_text_cleaning(self):
        chapters, _ = ap.load_book(fixture("book.txt"))
        text = "\n".join(p for c in chapters for p in c["paras"])
        self.assertEqual(len(chapters), 2, [c["title"] for c in chapters])
        for gone in ("Publisher's note", "Licence text", "[1]", "THE LAMP OF VESSARINE", "\u00ad", "exam- ple"):
            self.assertNotIn(gone, text)
        self.assertNotRegex(text, r"(?m)^\s*1[2-5]\s*$")
        for kept in ("an example of", "softened", "who was waiting", "the well-known lamp", "* * *"):
            self.assertIn(kept, text)

    def test_sentences(self):
        text = ("Mr. Oakes met Dr. Harrow in St. Paul. It was No. 5, by J. K. Smith, e.g. this one. "
                "So did I. Then we left.")
        found = [text[a:b] for a, b in ap.split_sentences(text)]
        self.assertEqual(found, ["Mr. Oakes met Dr. Harrow in St. Paul.", "It was No. 5, by J. K. Smith, e.g. this one.",
                                 "So did I.", "Then we left."])

    def test_markdown(self):
        chapters, _ = ap.load_book(fixture("book.md"))
        text = "\n".join(p for c in chapters for p in c["paras"])
        self.assertNotIn("code that", text)
        self.assertNotIn("example.com", text)
        self.assertNotIn("[^1]", text)
        self.assertIn("First thing happened", text)

    def test_epub(self):
        path = os.path.join(self.tmp, "b.epub")
        make_epub(path)
        chapters, _ = ap.load_book(path)
        text = "\n".join(p for c in chapters for p in c["paras"])
        self.assertIn("1st of June. It was _la dolce vita_", text)
        self.assertIn("about the tide.", text)
        for gone in ("footnote", "42", "Contents list", "[2]"):
            self.assertNotIn(gone, text)
        self.assertLess(text.index("Chapter One"), text.index("Chapter Two"))

    def test_docx(self):
        path = os.path.join(self.tmp, "b.docx")
        make_docx(path)
        chapters, _ = ap.load_book(path)
        self.assertEqual([c["title"] for c in chapters], ["The Harbour", "The Night"])
        self.assertNotIn("7", "".join(chapters[0]["paras"]))

    def test_bad_files(self):
        path = os.path.join(self.tmp, "broken.epub")
        with open(path, "wb") as f:
            f.write(b"not a zip")
        self.assertEqual(quiet("scan", path), 1)
        self.assertEqual(quiet("scan", os.path.join(self.tmp, "missing.txt")), 1)


class Numbers(unittest.TestCase):
    def test_words(self):
        self.assertEqual(ap.num_words(1205), "one thousand two hundred and five")
        self.assertEqual(ap.ordinal_words(21), "twenty-first")
        self.assertEqual(ap.ordinal_words(20), "twentieth")
        self.assertEqual(ap.year_words(1862), "eighteen sixty-two")
        self.assertEqual(ap.year_words(1905), "nineteen oh five")
        self.assertEqual(ap.roman_value("XIV"), 14)

    def test_same_tokens(self):
        for a, b in (("21", "twenty one"), ("1862", "eighteen sixty two"), ("$3.50", "three dollars and fifty cents"),
                     ("the 4th", "the fourth"), ("105", "a hundred and five".replace("a ", "one ")),
                     ("Chapter IV", "chapter four"), ("colour", "color"), ("to-day", "to day"), ("Mr.", "mister")):
            left = ap.reference_side(a).tokens
            right = ap.transcript_side([(w, None) for w in b.split()]).tokens
            self.assertEqual("".join(left), "".join(right), (a, b))


class Scan(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        cls.book = os.path.join(cls.tmp, "book.txt")
        shutil.copy(fixture("book.txt"), cls.book)
        with open(cls.book, "rb") as f:
            cls.original = f.read()
        assert quiet("scan", cls.book) == 0
        cls.out = os.path.join(cls.tmp, "book-prep")
        chapters, _ = ap.load_book(cls.book)
        cls.items = {(i.kind, i.written): i for i in ap.Scanner(chapters).run()}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def test_kinds(self):
        for key, spoken in ((("name", "Quellith"), ""), (("name", "Vessarine"), ""), (("currency", "\u00a35"), "five pounds"),
                            (("currency", "$3.50"), "three dollars and fifty cents"), (("date", "May 4, 1862"), "May the fourth, eighteen sixty-two"),
                            (("time", "3:30"), "three thirty"), (("unit", "5 km"), "five kilometres"),
                            (("roman", "Louis XIV"), "Louis the fourteenth"), (("roman", "CHAPTER II"), "CHAPTER two"),
                            (("abbreviation", "St. Paul"), "Saint Paul"), (("abbreviation", "No. 5"), "Number five"),
                            (("abbreviation", "e.g."), "for example"), (("number", "21st"), "twenty-first"),
                            (("url", "info@example.com"), "info at example dot com"), (("symbol", "&"), "and"),
                            (("year", "1899"), "eighteen ninety-nine"), (("homograph", "wind"), ""), (("homograph", "read"), ""),
                            (("foreign", "raison d'\u00eatre"), ""), (("foreign", "caf\u00e9"), ""), (("acronym", "BBC"), "B B C"),
                            (("break", "* * *"), "")):
            self.assertIn(key, self.items)
            self.assertEqual(self.items[key].spoken, spoken, key)
        self.assertTrue(any(k == "caps" for k, _ in self.items))
        for wrong in ("Mr", "He", "It", "The", "Now", "St", "May"):
            self.assertNotIn(("name", wrong), self.items)

    def test_files(self):
        report = read(os.path.join(self.out, "report.html"))
        for bad in ("<script", "http-equiv=\"refresh", "src=", "@import", "url("):
            self.assertNotIn(bad, report)
        self.assertIn("#f3ebdc", report)
        for name in ("report.csv", "replacements.csv"):
            self.assertTrue(os.path.getsize(os.path.join(self.out, name)))
        with open(self.book, "rb") as f:
            self.assertEqual(f.read(), self.original, "the book must not change")

    def test_apply_and_rescan(self):
        path = os.path.join(self.out, "replacements.csv")
        text = read(path).replace("Quellith,,", "Quellith,KWEL-ith,")
        with open(path, "w", encoding="utf-8-sig", newline="") as f:
            f.write(text)
        self.assertEqual(quiet("apply", self.out), 0)
        spoken = "".join(read(os.path.join(self.out, "chapters-spoken", f))
                         for f in sorted(os.listdir(os.path.join(self.out, "chapters-spoken"))))
        for want in ("KWEL-ith the smith", "Saint Paul Street", "five pounds", "Louis the fourteenth", "Number five",
                     "May the fourth, eighteen sixty-two", "info at example dot com"):
            self.assertIn(want, spoken)
        self.assertNotIn("Quellith", spoken)
        self.assertEqual(quiet("scan", self.book), 0)
        self.assertIn("Quellith,KWEL-ith,", read(path))


class Apply(unittest.TestCase):
    def test_whole_words_case_and_one_pass(self):
        r = ap.Replacer([("cat", "dog", ""), ("dog", "cow", ""), ("US", "U S", ""), ("5", "five", ""),
                         ("etc.", "et cetera", ""), ("Mr.", "Mister", ""), ("Siobhan", "shiv-AWN", "")])
        self.assertEqual(r("Cat, concat and CAT. A dog."), "Dog, concat and DOG. A cow.")
        self.assertEqual(r("US and us; 5 of 3.5, 5,000, $5 and 5."), "U S and us; five of 3.5, 5,000, $5 and five.")
        self.assertEqual(r("Pens, ink, etc. Then Mr. Lee."), "Pens, ink, et cetera. Then Mister Lee.")
        self.assertEqual(r("SIOBHAN! Siobhan's."), "SHIV-AWN! shiv-AWN's.")

    def test_spreadsheet_safety(self):
        self.assertEqual(ap.csv_safe("=1+1"), "'=1+1")
        self.assertEqual(ap.csv_unsafe("'="), "=")

    def test_semicolon_csv(self):
        fd, path = tempfile.mkstemp(suffix=".csv")
        os.close(fd)
        self.addCleanup(os.remove, path)
        with open(path, "w", encoding="utf-8") as f:
            f.write("written;spoken;count;note\nQuellith;KWEL-ith;3;x\n")
        self.assertEqual(ap.read_replacements(path), [("Quellith", "KWEL-ith", "x")])


# -- check: planted errors -------------------------------------------------

def make_transcript(text, rng, noise=False):
    """A transcript as a speech recogniser might write it, with three planted
    errors: a sentence left out, a sentence said twice and one name said wrong."""
    text = ap.strip_italics(text)[0]
    sentences = []
    for p in text.split("\n\n"):
        p = " ".join(p.split())
        if p and not ap.LONE_PUNCT.match(p):
            sentences += [p[a:b] for a, b in ap.split_sentences(p)]
    names = ap.book_names(ap.reference_side(text))
    long_ones = [i for i, s in enumerate(sentences) if 6 <= len(s.split()) <= 30 and 0 < i < len(sentences) - 1]
    with_name = [(i, w) for i in long_ones for w in re.findall(r"\b[A-Z][a-z]{3,}\b", sentences[i])
                 if w.lower() in names and not sentences[i].startswith(w)]
    name_at, name = rng.choice(with_name)
    free = [i for i in long_ones if abs(i - name_at) > 2]
    skip = rng.choice(free)
    twice = rng.choice([i for i in free if abs(i - skip) > 2])
    planted = {"skipped": sentences[skip], "repeated": sentences[twice], "name": name}
    out = []
    for i, s in enumerate(sentences):
        if i == skip:
            continue
        if i == name_at:
            s = re.sub(r"\b%s\b" % name, "Barnaby", s, count=1)
        out.append(s)
        if i == twice:
            out.append(s)
    words = []
    for w in " ".join(out).replace("\u2014", " ").split():
        w = re.sub(r"[^\w'\u2019$\u00a3&/.,:\-]", "", w).strip(".,:'\u2019-")
        if not ap.UPPER_ROMAN.match(w):
            w = w.lower()
        if not w:
            continue
        if noise:
            roll = rng.random()
            if roll < 0.004:
                continue
            if roll < 0.012 and len(w) > 4:
                w = w[:-1]
        words.append(w)
    return words, planted


def as_srt(words):
    def stamp(t):
        return "%02d:%02d:%02d,000" % (t // 3600, t // 60 % 60, t % 60)

    cues = []
    for n, i in enumerate(range(0, len(words), 10)):
        cues.append("%d\n%s --> %s\n%s\n" % (n + 1, stamp(n * 4), stamp(n * 4 + 4), " ".join(words[i:i + 10])))
    return "\n".join(cues)


def evaluate(text, seed, noise=False):
    words, planted = make_transcript(text, random.Random(seed), noise)
    fd, path = tempfile.mkstemp(suffix=".srt")
    os.close(fd)
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(as_srt(words))
        findings = ap.compare(text, ap.read_transcript(path))[0]
    finally:
        os.remove(path)

    def tokens(s):
        return set(ap.tokens_of(s))

    hits, false_alarms = {}, []
    for f in findings:
        if f.kind == "skipped" and len(tokens(f.book) & tokens(planted["skipped"])) >= 0.7 * len(tokens(planted["skipped"])):
            hits["skipped"] = f
        elif f.kind == "repeated" and len(tokens(f.heard) & tokens(planted["repeated"])) >= 0.7 * len(tokens(planted["repeated"])):
            hits["repeated"] = f
        elif f.kind == "name" and planted["name"].lower() in tokens(f.book) and "barnaby" in tokens(f.heard):
            hits["name"] = f
        elif f.kind in ap.PLACES:
            false_alarms.append(f)
    return hits, false_alarms, planted


class Check(unittest.TestCase):
    STORY = "\n\n".join([
        "Quellith opened the shop at seven and lit the small lamp by the window. The street was still dark and cold.",
        "A boy came running from the harbour with a letter for Quellith. He said that 21 boats had not come home.",
        "The smith read it twice and put it in his pocket. Then he took his coat from the hook behind the door.",
        "Nobody in Vessarine had seen such a storm since 1862, and the old men talked of nothing else all week.",
        "By noon the wind had dropped. The women stood on the wall and counted the sails one after another.",
        "In the evening Quellith walked home along the river, where the water was brown and very fast.",
        "He found the door open and the fire out. On the table lay the lamp he had sold that morning to Harrow.",
        "For a long while he did not move at all. At last he sat down and began to clean the glass with his sleeve.",
    ])

    def test_planted_errors(self):
        for seed in range(30):
            hits, false_alarms, planted = evaluate(self.STORY, seed)
            self.assertEqual(sorted(hits), ["name", "repeated", "skipped"], (seed, planted))
            self.assertEqual([(f.kind, f.book, f.heard) for f in false_alarms], [], seed)
            self.assertIsNotNone(hits["skipped"].time)

    def test_perfect_reading(self):
        words = [(w, None) for w in self.STORY.replace("21", "twenty one").replace("1862", "eighteen sixty two").split()]
        self.assertEqual(ap.compare(self.STORY, words)[0], [])

    def test_formats_and_report(self):
        tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, tmp)
        chapter = os.path.join(tmp, "c.txt")
        with open(chapter, "w", encoding="utf-8") as f:
            f.write("The <b> boats came home at last.")
        files = {
            "a.vtt": "WEBVTT\n\n00:01.000 --> 00:04.000\n<v A>the boats came home</v>\n\n00:04.000 --> 00:06.000\nat last\n",
            "a.json": '{"segments":[{"start":1,"end":6,"text":"x","words":[{"word":" The","start":1},{"word":" boats","start":2},'
                      '{"word":" came","start":3},{"word":" home","start":4},{"word":" at","start":5},{"word":" last.","start":5.5}]}]}',
            "b.json": '{"segments":[{"start":1,"end":6,"text":"The boats came home at last."}]}',
            "a.txt": "The boats came home at last.",
        }
        for name, content in files.items():
            path = os.path.join(tmp, name)
            with open(path, "w", encoding="utf-8") as f:
                f.write(content)
            self.assertGreaterEqual(len(ap.read_transcript(path)), 6, name)
            out = os.path.join(tmp, name + ".html")
            self.assertEqual(quiet("check", chapter, path, "--out", out), 0)
            self.assertIn("speech recognition mistake can look like a narration mistake", read(out))
            self.assertNotIn("<b> boats", read(out))


class SoundsAndTimes(unittest.TestCase):
    def same(self, book, heard):
        return ap.sounds_same(ap.reference_side(book).tokens,
                              ap.transcript_side([(w, None) for w in heard.split()]).tokens)

    def test_sounds_the_same(self):
        for book, heard in (("Windibank", "Windy Bank"), ("Hosmer", "Hozmer"), ("Leadenhall", "Ledenhall"),
                            ("McCauley", "Macaulay"), ("Paramore", "Perrimore"), ("draught", "draft"),
                            ("barque", "bark"), ("Goodwins", "good winds"), ("writer", "rider"),
                            ("stevedore", "Steve Adore"), ("Openshaw's", "open shawls"), ("fulfilment", "fulfillment"),
                            ("neighbourhood", "neighborhood"), ("I am", "I'm"), ("K. K. K.", "Kay Kay Kay")):
            self.assertTrue(self.same(book, heard), (book, heard))

    def test_sounds_different(self):
        for book, heard in (("Holmes", "Barnaby"), ("Watson", "Wilson"), ("muff", "mouth"), ("Ross", "Kowalski"),
                            ("do not go", "do go"), ("can", "can't"), ("four thousand", "forty")):
            self.assertFalse(self.same(book, heard), (book, heard))

    def test_glued_pieces(self):
        fd, path = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        self.addCleanup(os.remove, path)
        with open(path, "w", encoding="utf-8") as f:
            f.write('{"segments":[{"words":[{"word":" paid","start":0,"end":1},{"word":" 14","start":1,"end":2},'
                    '{"word":",000","start":2,"end":3}]}]}')
        self.assertEqual([w[0] for w in ap.read_transcript(path)], ["paid", "14,000"])

    def test_hole_in_time_is_not_a_skip(self):
        text = Check.STORY
        lost = "The smith read it twice and put it in his pocket."
        words, now = [], 0.0
        for w in text.split():
            words.append((w, now, now + 0.3))
            now += 0.4
        a = text.split(".")[0].split().__len__()
        first = text[:text.index(lost)].split().__len__()
        last = first + len(lost.split())
        dropped = words[:first] + words[last:]
        cut = words[:first] + [(w, s - 4.4, e - 4.4) for w, s, e in words[last:]]
        self.assertTrue(a)
        self.assertEqual([f.kind for f in ap.compare(text, dropped)[0]], ["missed"])
        self.assertEqual([f.kind for f in ap.compare(text, cut)[0]], ["skipped"])


@unittest.skipUnless(real_narration.available(), "no local narration transcripts")
class RealNarration(unittest.TestCase):
    def test_planted_errors_and_noise(self):
        for name in real_narration.CHAPTERS:
            result, missed, untouched = real_narration.evaluate(name)
            count = ap.places(untouched)
            print("\n  %s real: skipped %d/%d, repeated %d/%d, name %d/%d, skips filed as recogniser holes %d, "
                  "places on the untouched file %d"
                  % ((name,) + result["skipped"] + result["repeated"] + result["name"] + (missed, count)),
                  end="", file=sys.stderr)
            self.assertLessEqual(count, 12)
            for kind, (found, planted) in result.items():
                self.assertGreaterEqual(found, planted - 1, (name, kind))


@unittest.skipUnless(os.path.isdir(BOOKS), "no local test books")
class RealBooks(unittest.TestCase):
    def test_planted_errors_in_real_chapters(self):
        totals = {}
        for name in ("alice.txt", "sherlock.epub", "franklin.txt"):
            path = os.path.join(BOOKS, name)
            if not os.path.isfile(path):
                continue
            chapters, _ = ap.load_book(path)
            texts = ["\n\n".join(c["paras"]) for c in chapters if 1500 < len(" ".join(c["paras"]).split()) < 12000][:8]
            for noise in (False, True):
                found = alarms = planted = 0
                for seed, text in enumerate(texts):
                    hits, false_alarms, _ = evaluate(text, seed, noise)
                    found += len(hits)
                    planted += 3
                    alarms += len(false_alarms)
                    if os.environ.get("SHOW"):
                        for f in false_alarms[:4]:
                            print(name, noise, f.kind, repr(f.book[:60]), repr(f.heard[:60]))
                words = sum(len(t.split()) for t in texts)
                label = "noisy" if noise else "clean"
                print("\n  %s %s: %d of %d planted errors found, %d other findings in %d words (%d chapters)"
                      % (name, label, found, planted, alarms, words, len(texts)), end="", file=sys.stderr)
                totals[(name, noise)] = (found, planted)
        for key, (found, planted) in totals.items():
            self.assertGreaterEqual(found, planted - 1, key)


if __name__ == "__main__":
    unittest.main(verbosity=1)
