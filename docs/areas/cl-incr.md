# cl-incr: verification speed

Goal: a change to one fn costs the checking of what it can affect. Design, measurements and why each step is safe:
`docs/design/incremental-verification.md`.

| Step | State |
|---|---|
| Measure: Z3 against the front end, slowest modules and fns, over the 12 crates | done (design, "Where the time goes") |
| Replay by exact text: `tools/incr/z3.py`, used by `quick.sh` and `prepush.sh`; `verify.sh` refuses it | done, self-test `tools/incr/selftest.sh` |
| How much of a real batch replays; whether a key per check, not per process, is worth its weaker claim | measuring |
| Skip the front end of a crate whose own sources and imported interfaces are unchanged | next |
| Slowest fns and modules, and every fn above 5,000,000 rlimit | next |
