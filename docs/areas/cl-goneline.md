# cl-goneline: the gone line as one branch (row e5-deadlines, premise `acts_allowed`)

`phase-cl-goneids` (fb07b68b5) with `phase-cl-goneshut` (up to 3913addc9), `phase-cl-gone2` (24575bb84) and `phase-srv-int`
(b460a5db0, batch 12) merged. Notes of the parts: cl-gone.md, cl-goneids.md, cl-goneids-pn.md, cl-goneshut.md.

## What the merge kept

- `gone_idle::gone_excused`: nothing of a connection `master::spent` speaks of, and at one address nothing where the server was asked
  or a later packet of a datagram ended the connection (`closed_led`).
- `master/gone.rs` and `gone::kept_till`: no client's token cuts a closing or draining period.
- `gone_first::took_whole`: a packet that has us retire IDs is no excuse at one address. A merge took the other side's `took_or_why`,
  with an `asks_retire` disjunct; `lemma_lift_took` then ran out. The stricter form is back.
- `lifecycle::enter_draining` keeps the closing deadline (RFC 9000 §10.2.2).
- `lemma_gone_timed`: the `spent` case returns first; the other branches are `phase-cl-goneshut`'s.
- `proof-callers` passes with the same `MAX_UNCALLED`: of the three born lemmas of cl-goneids.md, `quictls::lemma_born_rtt` is called by
  `gone_tls` and the two shell ones are gone with `born_gone.rs`.

## What broke though the text merged

A module only one side changed can rest on a contract the other side changed, so check whole crates after a merge like this one.

- `gone_tls`, `gone_lead`: `lemma_ender_whole`'s equation holds only for a unit that does not end the life.
- `amps_named`: `Unit::Dropped` is a datagram `theorem::shell_route` calls NewInitial, not `route_spec`; what its private lemmas need, and now
  ask, is that the ID leads to no connection.
- With batch 12: `accept_mid` counts failures and goes over passes (`quictls::qsg::born_rtt`); `said_acts` takes the datagram's bytes
  (`shell::later`); `pipe_mid`'s reset is at `w.path`.
- `quick.sh CRATE/MOD` passes fns of 8M to 12M (it runs at rlimit 4). Read `target/quick/CRATE.MOD.json` with `tools/rl.py`.

## Generated files

`conn_reset_at` had been split by hand out of `conn_step_on_reset_candidate`; `tools/sc_conn_view.py` now emits both
(docs/rca/2026-12-29-conn-view-hand-split.md).

## Left to the batch merge

`mutants.sh check` is red: 10 patches apply with an offset (9b2-M30, ACQ-new_cid, BURST-M1, BURST-M2, SCM-qs_body, SCM-qs_send, T1-M2,
T1-M5, T1-M6, U2-M1) and ACQ-stream_close, CLS-M7, RFCQ-M3 not at all. ACQ-stream_close and CLS-M7 patch the same
`enter_closing` line in `rx_frames.rs` (now `false, c,`); RFCQ-M3's close is now `close_internal_may(c, may)`, so its digest in
`mutants-changes.txt` changes with it, and whether Verus still kills it has not been run.

## Not in this branch

Accepted since, to follow: `phase-cl-goneshut` 567237ea4, `phase-cl-credit` 7c7880d68. `phase-cl-asleep4` a1ad4dfbe is not merged.
`phase-cl-gone2` 228529b44 (a closing connection that can number nothing keeps its period) is not merged either: it conflicts in
`gone_first.rs`, `gone_kept.rs`, `gone_pn.rs`, `gone_tls.rs`.
