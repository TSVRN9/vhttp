#!/bin/sh
set -eu
set -o pipefail
# deps-gate.sh [ROOT [META]]: the direct dependencies of every crate under ROOT/crates equal its lines in tools/deps-allow.txt:
# `CRATE: DEP ..` (normal, required), `CRATE dev: DEP ..` and `CRATE build: DEP ..` (each required iff there are such
# dependencies), names sorted. They are read from `cargo metadata --all-features --locked`, so a dependency of any target and an
# optional one count. A line for a crate that does not exist, a second line for the same crate and kind, and a line of
# any other form fail. META is a file with canned `cargo metadata` output; without it the script runs cargo in ROOT.
# Empty or failed metadata is a failure.
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
allow=$root/tools/deps-allow.txt
fail() { echo "deps-gate: $*" >&2; exit 1; }
[ -s "$allow" ] || fail "no or empty $allow"
if [ $# -ge 2 ]; then
    meta=$(cat "$2") || fail "cannot read $2"
else
    meta=$(cd "$root" && cargo metadata --all-features --locked --format-version 1) || fail "cargo metadata failed"
fi
[ -n "$meta" ] || fail "empty cargo metadata output"
printf '%s\n' "$meta" | python3 -I -c '
import json, os, re, sys

def fail(msg):
    sys.exit("deps-gate: " + msg)

root = sys.argv[1]
want = {}  # (crate, kind) -> names
for l in open(root + "/tools/deps-allow.txt", encoding="utf-8").read().splitlines():
    m = re.fullmatch(r"([\w-]+)(?: (dev|build))?:((?: [\w-]+)*)", l)
    if not m:
        fail("tools/deps-allow.txt: cannot read the line %r" % l)
    key = m[1], m[2] or "normal"
    if key in want:
        fail("crate %s has several %s lines in tools/deps-allow.txt" % key)
    want[key] = m[3].split()

meta = json.load(sys.stdin)
pkgs = {p["id"]: p for p in meta["packages"]}
members = {pkgs[i]["name"]: i for i in meta["workspace_members"]}
nodes = {n["id"]: n for n in meta["resolve"]["nodes"]}
crates = sorted(d for d in os.listdir(root + "/crates") if os.path.isfile("%s/crates/%s/Cargo.toml" % (root, d)))
if not crates:
    fail("no crate under %s/crates" % root)
if sorted(members) != crates:
    fail("the workspace members %s are not the crates under crates/ %s" % (sorted(members), crates))
for c, kind in want:
    if c not in members:
        fail("tools/deps-allow.txt lists %s, which is not a crate under crates/" % c)
for c in crates:
    if (c, "normal") not in want:
        fail("crate %s has no line in tools/deps-allow.txt" % c)
    got = {"normal": [], "dev": [], "build": []}
    for d in nodes[members[c]]["deps"]:
        for kind in {k["kind"] or "normal" for k in d["dep_kinds"]}:
            got[kind].append(pkgs[d["pkg"]]["name"])
    for kind, names in got.items():
        w = want.get((c, kind), [])
        if sorted(names) != w:
            fail("crate %s: %s deps %r differ from tools/deps-allow.txt %r" % (c, kind, " ".join(sorted(names)), " ".join(w)))
print("deps-gate: %d crates match tools/deps-allow.txt" % len(crates))
' "$root" || exit 1
