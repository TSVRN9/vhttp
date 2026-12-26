#!/usr/bin/env python3
"""names.py [ROOT]: every item that the database's documents and comments name in backticks exists.

A document says "proved: `log::lemma_x`"; nobody runs a document, so a lemma that was planned, renamed or removed stays proved there
(docs/rca/2026-12-26-db-cited-lemma.md). Checked: in docs/db/**/*.md and in the comments of db/**/*.rs, each `path::name` and each `lemma_*` or
`theorem_*`. The last part of the path must be the name of an item, a field, a variant, a module or a macro somewhere in db/. Not checked: docs/db/reviews but answers.md,
which quote other versions, and that the item says what the sentence says."""
import re
import sys
from pathlib import Path

root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent)
rs = sorted(p for p in (root / "db").rglob("*.rs") if "target" not in p.parts)
md = [p for p in sorted((root / "docs/db").rglob("*.md")) if p.parent.name != "reviews" or p.name == "answers.md"]

ITEM = re.compile(r"\b(?:fn|struct|enum|trait|type|const|static|mod|union|macro_rules!)\s+(?:r#)?([A-Za-z_]\w*)")
MEMBER = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*(?::|,|\(|\{|$)", re.M)
CITED = re.compile(r"`([A-Za-z_][\w:.]*?)(?:\([^`]*\))?`")
# paths into what db/ does not define
FOREIGN = {"std", "core", "alloc", "vstd", "verifier", "crc32fast", "libc"}

have, mentions = set(), []
for p in rs:
    text = p.read_text()
    code = re.sub(r"//.*", "", text)
    have |= set(ITEM.findall(code)) | set(MEMBER.findall(code)) | {p.stem}
    mentions += [(p, i, line[line.index("//"):]) for i, line in enumerate(text.splitlines(), 1) if "//" in line]
for d in (root / "db").iterdir():
    have.add(d.name.replace("-", "_"))
for p in (root / "db").glob("*/Cargo.toml"):
    have.add(re.search(r'^name = "(.*)"', p.read_text(), re.M).group(1).replace("-", "_"))
for p in md:
    mentions += [(p, i, line) for i, line in enumerate(p.read_text().splitlines(), 1)]

bad = 0
for p, i, line in mentions:
    for name in CITED.findall(line):
        parts = re.split(r"::|\.", name)
        last = parts[-1]
        if not ("::" in name or re.match(r"(lemma|theorem)_", last)) or not last or parts[0] in FOREIGN:
            continue
        if last not in have:
            print(f"{p.relative_to(root)}:{i}: `{name}` is nowhere in db/")
            bad += 1
sys.exit(1 if bad else 0)
