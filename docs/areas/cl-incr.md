# cl-incr: verification speed

Goal: a change to one fn costs the checking of what it can affect. Design, measurements and why each step is safe:
`docs/design/incremental-verification.md`.

| Step | State |
|---|---|
| Measure: Z3 against the front end, slowest modules and fns, over the 12 crates | done (design, "Where the time goes") |
| Replay by exact text: `tools/incr/z3.py`, used by `quick.sh` and `prepush.sh`; `verify.sh` refuses it | done, self-test `tools/incr/selftest.sh` |
| How much of a real batch replays; whether a key per check is worth its weaker claim | done: 91% and 62%; no gain, not taken |
| `scripts/ready.sh`, a few minutes before a `Ready:` line, on the modules a change can reach (`tools/incr/affected.py`) | done, self-test in `tools/incr/selftest.sh` |
| Skip a crate's whole run, front end too, when its code and the declarations below it are unchanged (`tools/incr/cratekey.py`; prepush.sh, ready.sh) | done |
| tls's budget-less twins (unused, 17% of the crate's rlimit) | gone |
| Slowest fns and modules, and every fn above 5,000,000 rlimit: shell, quictls and quic first | shell's `UnitsG` done (7.3M to 5.6M at most); quictls next |
