#!/usr/bin/env python3
"""List every numbered statement and display of the manuscript.

    python3 scripts/statement_map.py              write docs/statement-map.tsv
    python3 scripts/statement_map.py --check      fail if the committed map is out of date
    python3 scripts/statement_map.py --aux F      also compare the numbers with a LaTeX .aux file
    python3 scripts/statement_map.py --compare M  list what changed since the map M

The map has one line for each part, section, subsection, statement and numbered display, in the
order of the source, with these tab-separated columns:

    label         the LaTeX label; further labels of the same statement follow after `;`
    number        the printed number
    kind          part, section, subsection, display, or the kind of statement
    title         the printed title
    fingerprint   a hash of the text, unchanged by links, layout and labels

The first line records the SHA-256 of the source. Numbers are computed from the source, so the
script needs no LaTeX. `--aux` checks them against LaTeX's own.
"""

import argparse
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.tex"
MAP = ROOT / "docs/statement-map.tsv"

STATEMENTS = ("theorem", "proposition", "lemma", "corollary", "definition", "example", "remark",
              "construction")
DISPLAYS = ("equation", "align", "gather")


def group(text, start):
    """The balanced `{...}` group that opens at `start`, and the position after it."""
    assert text[start] == "{", text[start:start + 40]
    depth, i = 0, start
    while True:
        c = text[i]
        if c == "\\":
            i += 2
            continue
        depth += (c == "{") - (c == "}")
        i += 1
        if depth == 0:
            return text[start + 1:i - 1], i


def drop(text, macro, arity, keep=None):
    """Remove `\\macro{..}..{..}`, or replace it by its argument number `keep`."""
    out, i = [], 0
    pattern = re.compile(r"\\" + macro + r"\*?(?![A-Za-z])")
    while True:
        m = pattern.search(text, i)
        if not m:
            return "".join(out) + text[i:]
        out.append(text[i:m.start()])
        j, args = m.end(), []
        if j < len(text) and text[j] == "[":
            j = text.index("]", j) + 1
        for _ in range(arity):
            while text[j].isspace():
                j += 1
            arg, j = group(text, j)
            args.append(arg)
        if keep is not None:
            out.append(args[keep])
        i = j


def normalize(text):
    """The text without links, labels and layout, so that only changes of content show."""
    for macro, arity, keep in (("resultmark", 4, None), ("label", 1, None), ("cite", 1, None),
                               ("bookmark", 1, None)):
        text = drop(text, macro, arity, keep)
    for _ in range(3):
        for macro in ("termref", "jumpto", "defterm", "hyperref", "indexedterm"):
            if macro == "hyperref":
                text = re.sub(r"\\hyperref\[[^]]*\]", "", text)
            else:
                text = drop(text, macro, 2, 1)
    text = re.sub(r"\\(resultnumber)\{[^{}]*\}", "", text)
    text = re.sub(r"\\(plainnumber|eqref|[cC]ref|ref)\*?(?=\{)", r"\\cref", text)
    text = re.sub(r"\\(leavevmode|begingroup|endgroup|diagramtype|displaystyle|noindent|par|quad|"
                  r"qquad|nonumber|bigl|bigr|Bigl|Bigr|left|right|small)(?![A-Za-z])", "", text)
    text = re.sub(r"\\[,;!: ]|~", " ", text)
    return re.sub(r"\s+", "", text)


def fingerprint(text):
    return hashlib.sha256(normalize(text).encode()).hexdigest()[:12]


def title_text(title):
    title = drop(title, "texorpdfstring", 2, 0)
    return re.sub(r"\s+", " ", title.replace("~", " ")).strip()


def strip_comments(tex):
    """Blank out LaTeX comments without moving any character."""
    return re.sub(r"(?<!\\)%[^\n]*", lambda m: " " * len(m[0]), tex)


def roman(n):
    out = ""
    for value, digit in ((10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")):
        while n >= value:
            out, n = out + digit, n - value
    return out


def read_source(path):
    raw = Path(path).read_bytes()
    tex = strip_comments(raw.decode("utf-8"))
    begin = tex.index("\\begin{document}")
    token = re.compile(
        r"\\(?P<head>part|paperappendix|section|subsection)(?P<star>\*?)\{"
        r"|\\begin\{(?P<env>maintheorem|" + "|".join(STATEMENTS + DISPLAYS) + r")\}")
    rows = []
    part = section = subsection = statement = equation = main = appendix = 0

    def section_number():
        return f"{chr(64 + appendix)}.{section}" if appendix else str(section)

    def label_after(position):
        m = re.compile(r"\s*\\label\{([^}]*)\}").match(tex, position)
        return m[1] if m else ""

    def displays(body):
        """Number the displays in `body`, which lie in the current section."""
        nonlocal equation
        for m in re.finditer(r"\\begin\{(" + "|".join(DISPLAYS) + r")\}(.*?)\\end\{\1\}", body,
                             re.S):
            pieces = [m[2]] if m[1] == "equation" else re.split(r"\\\\(?:\[[^]]*\])?", m[2])
            for piece in pieces:
                if re.search(r"\\(nonumber|notag)(?![A-Za-z])", piece) or not piece.strip():
                    continue
                equation += 1
                labels = re.findall(r"\\label\{([^}]*)\}", piece)
                rows.append((";".join(labels), f"({section_number()}.{equation})", "display", "",
                             fingerprint(piece)))

    position = begin
    while True:
        m = token.search(tex, position)
        if not m:
            break
        if m["head"]:
            title, end = group(tex, m.end() - 1)
            title, label = title_text(title), label_after(end)
            position = end
            if m["star"]:
                continue
            if m["head"] == "part":
                part += 1
                rows.append((label, roman(part), "part", title, "-"))
            elif m["head"] == "paperappendix":
                appendix += 1
                section = subsection = statement = equation = 0
                rows.append((label, chr(64 + appendix), "part", title, "-"))
            elif m["head"] == "section":
                section += 1
                subsection = statement = equation = 0
                rows.append((label, section_number(), "section", title, "-"))
            else:
                subsection += 1
                rows.append((label, f"{section_number()}.{subsection}", "subsection", title, "-"))
            continue
        env = m["env"]
        end = tex.index("\\end{" + env + "}", m.end())
        body = tex[m.end():end]
        position = end
        if env in DISPLAYS:
            displays(tex[m.start():end + len(env) + 6])
            continue
        if env == "maintheorem":
            main += 1
            number = chr(64 + main)
        else:
            statement += 1
            number = f"{section_number()}.{statement}"
        mark = re.search(r"\\resultmark\{\d\}\{([^}]*)\}\{[^}]*\}(?=\{)", body)
        if mark:
            first, title = mark[1], title_text(group(body, mark.end())[0])
        else:
            first, title = "", ""
        # Labels of the statement itself, not of the displays inside it.
        outside = re.sub(r"\\begin\{(" + "|".join(DISPLAYS) + r")\}.*?\\end\{\1\}", "", body,
                         flags=re.S)
        labels = re.findall(r"\\label\{([^}]*)\}", outside)
        if first in labels:
            labels.remove(first)
        labels = ([first] if first else []) + labels
        optional = re.match(r"\s*\[", body)
        content = body
        if optional and mark:
            content = body[body.index("\\label"):]
        rows.append((";".join(labels), number, "theorem" if env == "maintheorem" else env, title,
                     fingerprint(content)))
        displays(body)
    return hashlib.sha256(raw).hexdigest(), rows


def render(sha, rows):
    head = f"# source-sha256: {sha}\nlabel\tnumber\tkind\ttitle\tfingerprint\n"
    return head + "".join("\t".join(r) + "\n" for r in rows)


def read_map(path):
    lines = Path(path).read_text(encoding="utf-8").split("\n")
    sha = lines[0].split(": ")[1]
    return sha, [tuple(l.split("\t")) for l in lines[2:] if l]


def is_statement(row):
    return row[2] not in ("part", "section", "subsection", "display")


def check_aux(rows, aux):
    text = Path(aux).read_text(encoding="utf-8", errors="replace")
    printed = dict(re.findall(r"\\newlabel\{([^}@]*)\}\{\{(?:\\textup\s*\{)?\(?([^{}()]*)\)?\}?\}",
                              text))
    bad = 0
    for label, number, kind, *_ in rows:
        for l in filter(None, label.split(";")):
            if printed.get(l) != number.strip("()"):
                print(f"{l}: the map says {number}, LaTeX says {printed.get(l)}")
                bad += 1
    unlabelled = [r[1] for r in rows if (is_statement(r) or r[2] == "display") and not r[0]]
    print(f"compared with {aux}: {bad} differences; without a label: {unlabelled or 'none'}")
    return bad


def compare(old, new):
    """What changed from the map `old` to the map `new`, matched by label."""
    def by_label(rows):
        return {r[0].split(";")[0]: r for r in rows if r[0] and r[2] not in
                ("part", "section", "subsection")}
    a, b = by_label(old), by_label(new)
    for name, keep in (("statements", is_statement), ("displays", lambda r: r[2] == "display")):
        x = {l: r for l, r in a.items() if keep(r)}
        y = {l: r for l, r in b.items() if keep(r)}
        both = [l for l in y if l in x]
        moved = [l for l in both if x[l][1] != y[l][1]]
        text = [l for l in both if x[l][4] != y[l][4]]
        print(f"{name}: {len(x)} before, {len(y)} now; {len(both)} in both, of which "
              f"{len(moved)} renumbered and {len(text)} with a changed text")
        for title, rows in (("removed", [x[l] for l in x if l not in y]),
                            ("new", [y[l] for l in y if l not in x]),
                            ("changed text", [y[l] for l in text])):
            if rows:
                print(f"  {title}: " + ", ".join(r[1] for r in rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tex", default=SOURCE, help="the LaTeX source")
    parser.add_argument("--out", default=MAP, help="the map to write or check")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--aux")
    parser.add_argument("--compare", metavar="MAP")
    args = parser.parse_args()
    sha, rows = read_source(args.tex)
    counts = {}
    for r in rows:
        key = "statements" if is_statement(r) else r[2] + "s"
        counts[key] = counts.get(key, 0) + 1
    print(f"source {sha[:8]}: " + ", ".join(f"{n} {k}" for k, n in counts.items()))
    labels = [l for r in rows for l in r[0].split(";") if l]
    twice = sorted({l for l in labels if labels.count(l) > 1})
    if twice:
        sys.exit(f"labels used twice: {twice}")
    failed = False
    if args.aux:
        failed = check_aux(rows, args.aux) > 0
    if args.compare:
        compare(read_map(args.compare)[1], rows)
    text = render(sha, rows)
    if args.check:
        if Path(args.out).read_text(encoding="utf-8") != text:
            sys.exit(f"{args.out} does not match the source; run scripts/statement_map.py")
        print(f"{Path(args.out).name} matches the source")
    elif not args.compare:
        Path(args.out).write_text(text, encoding="utf-8")
        print(f"wrote {args.out}")
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
