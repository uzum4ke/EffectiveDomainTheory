#!/usr/bin/env python3
"""Move the numbers cited in comments from one draft of the manuscript to another.

    python3 scripts/renumber.py OLD.tsv NEW.tsv            report what would change
    python3 scripts/renumber.py OLD.tsv NEW.tsv --write    change the files

OLD and NEW are maps made by scripts/statement_map.py. Statements and displays are matched by
label, sections and subsections by title or, when the title changed, by the statements they contain.

Only comments of the Lean files are read: `/- ... -/` and `-- ...`. Three kinds of citation move:

    Theorem 34.16, Lemmas 4.7 and 4.8, 16.5(3)     statements
    (34.12), display (34.12), eq. (34.12)          displays
    §34, §§24-29, §34.6                            sections and subsections

Numbers of other papers, as in "Ramesh, Definition 2.8", stay. Every number is moved at once, so a number that is both old and new is not moved twice. The library
records which draft its numbers follow, in a comment of the root module. The script refuses to run
from any other draft, and updates the comment when it writes.

Numbers that need a reader are listed and left alone: numbers of a statement or subsection that was
removed, and numbers in a comment that mentions the earlier manuscript, *Synthetic Algorithmic
Information and Randomness*. A file whose header says that its numbers refer to that manuscript is
skipped, except that its citations of "the manuscript's" statements are listed.
"""

import argparse
import re
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from statement_map import ROOT, is_statement, read_map  # noqa: E402

LIBRARY = ROOT / "EffectiveDomainTheory"
ROOT_MODULE = ROOT / "EffectiveDomainTheory.lean"
STAMP = re.compile(r"(Numbers in docstrings follow the manuscript source )([0-9a-f]{8})")

# A file with this sentence follows the numbering of the earlier manuscript.
FOREIGN_FILE = re.compile(r"numbers\s+refer\s+to\s+the\s+earlier\s+manuscript")
# A comment with one of these may cite both manuscripts.
MIXED = re.compile(r"Synthetic\s+Algorithmic|earlier\s+manuscript")
CURRENT = re.compile(r"[Tt]he manuscript['’]s\s+(?:\w+\s+)?$")

NUMBER = r"(?:A\.\d+\.\d+|[1-9]\d?\.\d{1,2})"
CITATION = re.compile(
    r"(?P<sec>§§?\s?)(?P<s1>\d{1,2}(?:\.\d{1,2})?)(?:(?P<dash>[–-]|\s?,\s?|\s(?:and|or|to)\s)"
    r"(?P<s2>\d{1,2}(?:\.\d{1,2})?)(?![\d(]))?"
    r"|(?P<open>\()(?P<disp>" + NUMBER + r")(?P<close>\))"
    r"|(?<![\w.§/])(?P<stmt>" + NUMBER + r")(?![\w]|\.\d)")
KINDS = r"(?:Theorem|Proposition|Lemma|Corollar(?:y|ies)|Definition|Example|Remark|Construction)s?"
KIND = re.compile(KINDS + r"\s*$")
# Papers cited with their own numbers: "Ramesh, Definitions 1.18, 1.19 and 2.1", "Bauer's
# Proposition 3.1".
PAPER = re.compile(r"(?:Ramesh|Bauer)(?:['’]s)?,?\s+\(?(?:" + KINDS +
                   r"\s+|\d+\.\d+(?:,\s+and|,|\s+and)?\s+)*$")


class Moves:
    def __init__(self, old, new):
        def first(row):
            return row[0].split(";")[0]
        target = {first(r): r[1] for r in new if r[0]}
        self.statement = {r[1]: target.get(first(r)) for r in old if is_statement(r)}
        self.display = {r[1].strip("()"): (target.get(first(r)) or "").strip("()") or None
                        for r in old if r[2] == "display"}
        self.section = {}
        for level in ("section", "subsection"):
            home, titles, here = {}, {}, None
            for r in new:
                if r[2] == level:
                    here = r[1]
                    titles.setdefault(r[3], []).append(r[1])
                elif r[2] == "section" and level == "subsection":
                    here = None
                elif r[0] and here:
                    home[first(r)] = here
            here = None
            inside = {}
            for r in old:
                if r[2] == level:
                    here = r[1]
                    inside[here] = (r[3], Counter())
                elif r[2] == "section" and level == "subsection":
                    here = None
                elif r[0] and here and first(r) in home:
                    inside[here][1][home[first(r)]] += 1
            for number, (title, votes) in inside.items():
                same = titles.get(title, [])
                if len(same) == 1:
                    self.section[number] = same[0]
                elif votes:
                    most = max(votes.values())
                    best = [v for v in votes if votes[v] == most]
                    parent = self.section.get(number.rsplit(".", 1)[0])
                    stay = [v for v in best if v.rsplit(".", 1)[0] == parent]
                    self.section[number] = (stay or best)[0]
                else:
                    self.section[number] = None
        # A subsection with a new title and nothing numbered in it keeps its place when its section
        # has as many subsections as before.
        def places(rows, s):
            return [r[1] for r in rows if r[2] == "subsection" and r[1].rsplit(".", 1)[0] == s]
        for number, to in list(self.section.items()):
            s = number.rsplit(".", 1)[0]
            if to is None and s in self.section and self.section[s]:
                a, b = places(old, s), places(new, self.section[s])
                if len(a) == len(b):
                    self.section[number] = b[a.index(number)]


def comments(text):
    """The comments of a Lean file as (start, end), with nested block comments."""
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            start, depth, i = i, 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            yield start, i
        elif text.startswith("--", i):
            start = i
            i = text.find("\n", i)
            i = n if i < 0 else i
            yield start, i
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            i += 1


def move(comment, moves, report):
    """The comment with its numbers moved. `report` receives (what, old, new)."""
    def section(number):
        if number not in moves.section:
            report("unknown section", number, None)
            return number
        new = moves.section[number]
        if new is None:
            report("section to read", number, None)
            return number
        report("section", number, new)
        return new

    def one(m):
        if m["sec"]:
            out = m["sec"] + section(m["s1"])
            if m["s2"]:
                out += m["dash"] + section(m["s2"])
            return out
        if PAPER.search(comment[:m.start()]):
            return m[0]
        if m["disp"]:
            n = m["disp"]
            named = KIND.search(comment[:m.start()])
            table, what = ((moves.statement, "statement") if named or n not in moves.display
                           else (moves.display, "display"))
            left, right = "(", ")"
        else:
            n, left, right = m["stmt"], "", ""
            table, what = ((moves.statement, "statement") if n in moves.statement
                           else (moves.display, "display"))
        if n not in table:
            report("unknown number", n, None)
            return m[0]
        if table[n] is None:
            report("removed " + what, n, None)
            return m[0]
        report(what, n, table[n])
        return left + table[n] + right
    return CITATION.sub(one, comment)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("old")
    parser.add_argument("new")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--list", action="store_true", help="list every change")
    args = parser.parse_args()
    (old_sha, old), (new_sha, new) = read_map(args.old), read_map(args.new)
    root = ROOT_MODULE.read_text(encoding="utf-8")
    stamp = STAMP.search(root)
    if not stamp:
        sys.exit(f"{ROOT_MODULE.name} does not say which draft its numbers follow")
    if stamp[2] != old_sha[:8]:
        sys.exit(f"the library's numbers follow {stamp[2]}, not {old_sha[:8]}")
    moves = Moves(old, new)
    cited, moved, hand, foreign, files = Counter(), Counter(), [], [], 0
    for path in sorted(LIBRARY.rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        out, last = [], 0
        name = path.relative_to(ROOT)
        skip = FOREIGN_FILE.search(text)
        if skip:
            foreign.append(path.stem)
        for start, end in comments(text):
            body = text[start:end]
            if skip or MIXED.search(body):
                for m in CITATION.finditer(body):
                    if not skip or CURRENT.search(body[:m.start()]):
                        line = text.count("\n", 0, start + m.start()) + 1
                        hand.append(f"{name}:{line}: cites either manuscript: {m[0]}")
                continue

            def report(what, n, to, line=text.count("\n", 0, start) + 1):
                if to is None:
                    hand.append(f"{name}:{line}: {what} {n}")
                    return
                cited[what] += 1
                if n != to:
                    moved[what] += 1
                    if args.list:
                        print(f"{name}:{line}: {what} {n} -> {to}")
            out.append(text[last:start] + move(body, moves, report))
            last = end
        result = "".join(out) + text[last:]
        if result != text:
            files += 1
            if args.write:
                path.write_text(result, encoding="utf-8")
    for what in cited:
        print(f"{what}s: {cited[what]} cited, {moved[what]} moved")
    print(f"files changed: {files}")
    print(f"skipped, numbered after the earlier manuscript: {len(foreign)} files ({', '.join(foreign)})")
    print(f"to read by hand: {len(hand)}")
    for line in hand:
        print("  " + line)
    if args.write:
        ROOT_MODULE.write_text(STAMP.sub(lambda m: m[1] + new_sha[:8], root), encoding="utf-8")
        print(f"the library's numbers now follow {new_sha[:8]}")
    else:
        print("nothing written; use --write to change the files")


if __name__ == "__main__":
    main()
