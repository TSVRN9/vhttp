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
| tls's `build_flight` path (unused) and its lemmas | gone |
| Every fn above 5,000,000 rlimit on any of the 5 seeds split (what a merge pushes over the cap) | quictls done (4.9M at most); quic's lemma_sat_open, rs_loss_pass and on_frame_b done; shell in work; tls, h3, crypto and the rest of quic next |
| `hide` only where it pays: each one costs a quantifier over every spec fn | in work: measured fn by fn with and without, then on 5 seeds |
