# Check your book for words an AI narrator will mispronounce

Audiobook-prep reads your book and lists the words and places that a text to speech voice is likely to get wrong: names, words with two sounds, abbreviations, numbers and more. You fix them before you make the audio. Afterwards it compares the finished audio with the book and shows where something was skipped, said twice or said differently.

It is for authors and small producers who feed a book to a text to speech program, any program. This tool is open source (MIT). It is one Python file, it works without internet and it only reads your book.

![A report: the items to look at first, each with an example sentence](docs/report.png)

*The top of the report for The Adventures of Sherlock Holmes by Arthur Conan Doyle (Project Gutenberg).*

## Start

You need [Python](https://www.python.org/downloads/) 3.8 or newer. No packages.

1. Download the project (Code, then Download ZIP) and unpack it.
2. Open a terminal in that folder and run `python audiobook_prep.py scan mybook.epub`. EPUB, Word (.docx), .txt and Markdown work.
3. Open `report.html` in the new folder `mybook-prep`, next to your book.

## What you get

| In `mybook-prep` | What it is |
|---|---|
| `report.html` | The 20 items to look at first, then everything by kind, with an example sentence for each |
| `report.csv` | The same list for a spreadsheet |
| `chapters/` | Clean text, one file per chapter, without page numbers, running headers, footnote marks or broken words |
| `replacements.csv` | What is written and how it should be said. You edit this file |

Open `replacements.csv` in a spreadsheet or a text editor. Many rows are filled in already. For names, write the sound in the column `spoken`, for example `her-MY-oh-nee`. Rows you leave empty are not changed. Then run:

    python audiobook_prep.py apply mybook-prep

The changed chapters are written to `mybook-prep/chapters-spoken`. Only whole words are replaced. If you run `scan` again, the sounds you typed stay.

## Check the finished audio

Make a transcript of your audio with a speech to text program, for example Whisper. Then run:

    python audiobook_prep.py check mybook-prep/chapters/02-chapter-one.txt chapter-one.srt

The transcript can be .srt, .vtt, .txt or Whisper style .json. The best is .json with a time for every word. A report next to the transcript lists the places to listen to, each with its time code:

- skipped passages, repeated passages and extra words
- names that were heard differently, one row per name
- other words that were heard differently

Some findings are kept apart, so they don't cost you time. If the transcript has a silent hole long enough for the missing words, the report says that the recogniser probably missed them. Words that are written differently but sound the same, such as "draught" and "draft", are in a closed list. So are very small differences. Open these lists if you want to be sure.

A speech recognition mistake can look like a narration mistake, so listen at the time code. On three AI narrated Sherlock Holmes chapters of about 45 minutes each, recognised with faster-whisper small.en, the report asked to listen to 2, 6 and 17 places. Old money, foreign words and unusual names cause most of them.

## An example

From the Sherlock Holmes book (12 chapters, 104,579 words):

| Written | Times | Suggested | Why it is risky |
|---|---|---|---|
| St. Simon | 38 | Saint Simon | "St." can be Saint or Street |
| read | 36 | you decide | sounds like "reed" or "red" |
| lead | 10 | you decide | sounds like "leed" or "led" |
| Jabez | 8 | you write it | an unusual name |
| £ 1000 | 8 | one thousand pounds | money is said in another order |

The full report has 678 items. Start at the top and stop when the rest no longer matters to you.

## What it can't do

- It does not hear your voice program. It lists what is *likely* to go wrong. A good voice gets many of these right, and it can also fail on a word that is not listed.
- English books only.
- It cannot tell which sound of "read" or "lead" you need, or how your invented names sound.
- Names are found by their capital letter and spelling. Some ordinary words get into the list, such as "Majesty" or a character called "Mock Turtle". A name that only starts sentences is missed.
- Chapters are found by their headings. Look at the file names in `chapters/` before you use them. Unusual layouts, footnote texts and tables may need cleaning by hand.
- No PDF and no copy protected books. Save a PDF as Word or text first.
- The check works on words. It does not notice a wrong tone, a strange pause or a noise. A name said wrong can be written correctly by the speech recogniser and then it is not found.
- A wrong word that sounds almost like the right one can end up in the closed lists.

## Questions

**Why does text to speech say a name differently each time?**
The voice guesses from the spelling and the sentence. Write the name the way it sounds in `replacements.csv`, listen to one sentence, and change the spelling until it is right.

**How do I fix "read" and "lead" in an audiobook?**
Change that one sentence in the chapter file, or choose another word. Replacing every "read" in a book would break the other sentences, so the tool does not do it.

**Does it change my book?**
No. It writes new files in its own folder.

**Is my book uploaded anywhere?**
No. The tool has no network code and the report loads nothing from the internet.

**The spreadsheet changed my numbers. What now?**
Some spreadsheet programs turn `3:30` or `1862` into their own formats. Import those columns as text, or use a text editor.

## For developers

`python tests/run_tests.py` runs the tests. To also test on real books, put `alice.txt`, `sherlock.epub` and `franklin.txt` from [Project Gutenberg](https://www.gutenberg.org) (books 11, 1661 and 20203) in `tests/books-local/`.

## Licence

MIT, see [LICENSE](LICENSE).
