# cl-goneids-pn: "numbers used up" in the Gone clause

From docs/areas/cl-gone.md, "What told_retire, the reset token and the numbers would take", bullet "Numbers used up".

## What narrowed

`shell::gone_idle::gone_excused` had `gone_else_said` = `end_told || unproved && shut_said`, and `master::end_told` holds as soon as
`exists k: count_of(pkts, k) >= spent_count(k)`. It is now `shell::gone_pn::gone_else_dry`:

    told_why(h, a, at) || (unproved(a) || numbers_out(h, a)) && shut_said(h, cfg, l, a)

`told_why` is `end_told` without the count disjunct; `numbers_out` is that disjunct. The count alone excuses nothing now: a connection that
its numbers closed (no close, no reset) is shown to have `master::spent`, which `master::gone_ok` allows as it was.

Composes with `end_told_home` (no `told_retire`, the parent's part): drop both disjuncts.

## What is left

`numbers_out && shut_said`: a connection that began to close for a reason the acts show (`shut_said`) and then had no number for its
CONNECTION_CLOSE. Nothing is left of the case the bullet names (dropped because the numbers ran out while open).

## How

- quic `numbered::lemma_end_count` hands on which space had no number (`dry_space`); `ld_acked::lemma_la_grew`.
- quictls `ends::lemma_dry_transmit` (an open connection a transmit closes for good had no number, and sent nothing),
  `ends::lemma_transmit_log`, `qs_nums::lemma_live_ahead`.
- `transmit_step` gained a conjunct, `qs_nums::live_ahead(old)`: no space in use of an open connection has its keys discarded. So
  `compose::lemma_transmit_composes` requires it, and `qsg::ops` proves it.
- shell `gone_pn`: of 1-RTT, every number an ACK frame of the acts names is at most quic's largest acknowledged, since the connection was
  open just before and had processed all of every packet (`theorem_acked_all_rfc9001_6_1`), so `sent_since_ack` is at least the distance quic
  stopped at. Of Initial and Handshake, one packet per datagram and one generation of keys, so `sealed >= count_of`.

## Verus, learned here

- `hide(server_ok_run)`, `hide(run_ok)`, `hide(unit_ok)` in lemmas over a run made Z3 run out of rlimit with no quantifier to blame (a
  precondition it could not prove reads the same way). Without the hides, with `#[verifier::spinoff_prover]` and
  `assert(.. ) by { reveal(run_told) }`, each passed under 6M.
- `hide(f)` of a fn the body cannot reach panics Verus ("use of undeclared variable fuel%..").

## Checked

`scripts/quick.sh`, seed 0, rlimit 4; not the gate, no other seed. quictls whole: one failure, `qsg::worn::lemma_received_moved` (passed at the
base 739ca1465), mended with `spinoff_prover`; the module passes. shell whole: two failures, both there without this branch:
`shut_ticks::lemma_idle_unit` (rlimit, at 739ca1465; passes on origin/phase-cl-gone at 35b3df79c) and `home_crypto.rs:835` (precondition,
at 739ca1465 and at 35b3df79c). quic `api_spec::numbered`, `api_spec::ld_acked`, `conn::tx_collect`, `streams::hist` pass.
