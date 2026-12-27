#!/bin/bash --posix
set -eu
set -o pipefail
# dev.sh [TARGET..]: a proof's inner loop, in seconds. NOT a check: it verifies the targets in a cut copy of the crate (kept
# outside the repo) where every other proof is taken as true. Only scripts/quick.sh and the gates check the tree.
#   dev.sh                    the items whose text differs from HEAD, and the users of a contract or definition that changed
#   dev.sh CRATE/MOD[/FN]..   modules or fns (quic/conn::timers, quic/conn::timers/Connection::timeout_open_b), or a .rs file
#   SEED=3 dev.sh ..         the same on Z3's seed 3: five of them take a minute, where rlimit-seeds.sh takes an hour
#   dev.sh --selftest         a wrong assert is reported at its line, a compile error stops the run
exec python3 -I "$(cd "$(dirname "$0")/.." && pwd)/tools/dev.py" "$@"
