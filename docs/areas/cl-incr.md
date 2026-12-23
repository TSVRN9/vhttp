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
| Every fn of the shipped crates under 5,000,000 rlimit on 5 seeds, contracts unchanged | tls, crypto, quictls, quic, h3 split (`lemma_frame_step` was 8.2M, `accept` 7.6M, `rewrite_active` 7.4M); left to their owners: `poll_transmit_body_b`, `on_counted_one_b` (closes), `open_conn` (costmaster) |
| `hide` only where it pays: each one costs a quantifier over every spec fn | in work: measured fn by fn with and without, then on 5 seeds |
| quic's budget-less twins | left to costmaster, which deletes them and pays `on_polled_all` (01e03960, 2ada047d) |
| h3's budget-less twins (48M of the crate's 400M rlimit) | in work |
| tls's `parse_client_hello` and `negotiate` paths (unused) | after the TLS area lands: it edits those files |
| `proved:` rows that name unshipped fns | gate and 60 rows done (`docs/rca/2026-12-23-proved-of-unshipped-code.md`); 17 names left, in h3 and quic's streams |
| ct-check's time (7 min, 2.5 of them a linear type lookup in ct-front) | beside the seeds in prepush.sh; the lookup is fixed on costmaster's branch |
| After that: the front end's time | open |
