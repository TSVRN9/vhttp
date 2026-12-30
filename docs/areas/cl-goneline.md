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

## The second batch

Merged since: `phase-cl-goneshut` 8eea9dc81, `phase-cl-gone2` 92cd8eb08, `phase-cl-closedwake` edcdcad7d (it holds
`phase-cl-asleep4` a1ad4dfbe and `phase-cl-credit` 7c7880d68) and `phase-srv-int`. Row mm-held-close-late stays closed.

- **One narrowing to judge.** `uses_held::close_held` now also asks `!v_pn_dry()`: a closing connection that sent no close and can
  number no packet in a space in use is not excused there, so it stays in `uses_rest::lives_asleep_rest` and the premise asks a
  little more than on `phase-cl-asleep4`, whose base forgot such a connection. Row close-dry-held says why `master::spent` does
  not cover it.
- `quic`: the clause on a connection with no packet number left is part of `poll_transmit_ensures`, so the generated view keeps it;
  `v_pn_dry`, `v_tx_frozen` and their lemmas are hand-written in `conn_vocab/trans.rs`. The critic lemma about a kept close now
  requires a number left.
- `rewrite_active`'s exits with no ID left are in `leave_active` (rlimit); contract unchanged.
- `tools/rfc-quantity-allow.txt`: the digest of `recv_allowed_err` renewed; `cl-credit` had moved its lines only.
- Split for the rlimit, statements unchanged: `gone_tls` (`lemma_there_rest`, `lemma_read_said`, the opaque `unfailed_by`),
  `gone_tls_lone` (the opaque `lone_pre`), `quictls` (`lemma_receive_first`, `lemma_pump_unsampled`).

## Batch 13 (`phase-srv-int` 2e407c31f)

- A datagram that ends a connection now has recovery's acts woven among the unit's own (`ending_heard::cuts_here`), so
  `lemma_unit_step` can no longer say the whole acts are `put_all` of the unit's. It says `gone_spread::spread` of them: the same
  acts but for recovery's, in order, the first next to those before. The lone-packet lemmas of `gone_tls_lone` and `lemma_no_new`
  speak of places among the acts that are not recovery's (`rank_in`). No statement of the theorem changed.
- `lemma_late_new` had no arm for that datagram; `lemma_late_after` covers every arm by the strip equality
  (`gone_tls::lemma_unit_strip`), so `lemma_late_woven` and `gone_late::lemma_put_slight` are gone.
- For the rlimit: `gone_pn::lemma_dry_step`, `gone_tls_lone::lemma_none_refused`; `quictls` `lemma_pipe_cids` hides `pipe_mid`.
- `quic`: `lemma_probed_timeout` passes `v_armed` on, and `lemma_free_step` reveals it.
- Run after it: `quic`, `quictls`, `h3`, `shell` whole on seed 0; `cargo test`; cheap gates. Seeds 1-4 were not run after batch 13.
  Before it, `quic` `Connection::timeout_ends` took 9.15M on seed 3 (that module alone), over the cap; its contract was not
  changed here. `carryovers` is red on this branch alone: the subject of merge 040944b98 reads as a merge into main.

## Not in this branch

Nothing of the parts listed to this area is left out.
