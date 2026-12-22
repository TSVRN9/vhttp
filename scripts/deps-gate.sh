#!/bin/sh
set -eu
set -o pipefail
# deps-gate.sh [ROOT [META]]: the direct dependencies of every crate under ROOT/crates equal its lines in tools/deps-allow.txt:
# `CRATE: DEP ..` (normal, required), `CRATE dev: DEP ..` and `CRATE build: DEP ..` (each required iff there are such
# dependencies), sorted. A DEP is NAME for a workspace crate and NAME@VERSION for any other package. They are read from `cargo metadata --all-features --locked`, so a dependency of any target and an
# optional one count. A line for a crate that does not exist, a second line for the same crate and kind, and a line of
# any other form fail. The `pin NAME VERSION SOURCE CHECKSUM` lines equal the packages of ROOT/Cargo.lock that are not workspace
# crates, transitive ones included (CHECKSUM is `-` for a git package; a package without a source that is no
# workspace crate is refused), and every such package cargo resolves has its pinned source, so a version bump edits this list. META is a file with canned `cargo metadata` output; without it the script runs cargo in ROOT.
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
import json, os, re, sys, tomllib

def fail(msg):
    sys.exit("deps-gate: " + msg)

root = sys.argv[1]
want = {}  # (crate, kind) -> deps
pins = {}  # (name, version, source) -> checksum
for l in open(root + "/tools/deps-allow.txt", encoding="utf-8").read().splitlines():
    f = l.split(" ")
    if f[0] == "pin" and len(f) == 5 and all(f):
        if tuple(f[1:4]) in pins:
            fail("tools/deps-allow.txt pins %s %s twice" % (f[1], f[2]))
        pins[tuple(f[1:4])] = f[4]
        continue
    m = re.fullmatch(r"([\w-]+)(?: (dev|build))?:((?: [\w-]+(?:@[\w.+-]+)?)*)", l)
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
            p = pkgs[d["pkg"]]
            got[kind].append(p["name"] if members.get(p["name"]) == p["id"] else p["name"] + "@" + p["version"])
    for kind, names in got.items():
        w = want.get((c, kind), [])
        if sorted(names) != w:
            fail("crate %s: %s deps %r differ from tools/deps-allow.txt %r" % (c, kind, " ".join(sorted(names)), " ".join(w)))

try:
    lock = tomllib.load(open(root + "/Cargo.lock", "rb"))["package"]
except (OSError, ValueError, KeyError) as e:
    fail("cannot read the packages of %s/Cargo.lock: %r" % (root, e))
locked = {}
for p in lock:
    if "source" not in p:
        if p["name"] not in members or p["version"] != pkgs[members[p["name"]]]["version"]:
            fail("Cargo.lock has %s %s without a source, which is not a crate under crates/" % (p["name"], p["version"]))
        continue
    locked[p["name"], p["version"], p["source"]] = p.get("checksum", "-")
for k in sorted(locked.keys() | pins.keys()):
    if k not in pins:
        fail("Cargo.lock has %s %s from %s, which tools/deps-allow.txt does not pin" % k)
    if k not in locked:
        fail("tools/deps-allow.txt pins %s %s from %s, which is not in Cargo.lock" % k)
    if locked[k] != pins[k]:
        fail("%s %s: checksum %s in Cargo.lock differs from the pinned %s" % (k[0], k[1], locked[k], pins[k]))
for i, p in pkgs.items():
    if i not in members.values() and (p["name"], p["version"], p["source"]) not in pins:
        fail("cargo resolves %s %s from %s, which tools/deps-allow.txt does not pin" % (p["name"], p["version"], p["source"]))
print("deps-gate: %d crates and %d pinned packages match tools/deps-allow.txt" % (len(crates), len(pins)))
' "$root" || exit 1
