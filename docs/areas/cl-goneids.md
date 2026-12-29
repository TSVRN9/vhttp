# cl-goneids: `gone_excused`, the client's IDs and the packet numbers (row e5-deadlines, premise `acts_allowed`)

Branch `phase-cl-goneids`, on `phase-cl-gone`. Its note: docs/areas/cl-gone.md.

## `told_retire` (proved)

A connection to one address is no longer excused of `gone_ok` because a packet of the client's had us retire connection IDs.
`gone_idle::gone_excused` asks `gone_home::gone_else_home`, which is `gone_told::gone_else_said` less `master::told_retire`
(`gone_home::lemma_home_rejects`: a life with that ground alone is excused no more). `master.rs` and the server are unchanged.

| What | Where |
|---|---|
| quic closes for want of an ID only when another path holds the current one (`cur_taken`), so `stranded` has two paths | `conn/cids.rs` (`two_paths`), `conn/stream_count.rs` (`conn_stranded`, `conn_two_paths`) |
| a call that ends a connection by retirement leaves it `conn_stranded` | quictls `resets::drained_by`, `ends::call_over` |
| the run's reason `retire_end` has the second path | shell `gone.rs` |
| a slot of a life that stayed at one address has that address alone, so one path | `gone_home::lemma_addrs_home`, `lemma_one_path` |

The ID at or past the floor that a NEW_CONNECTION_ID leaves is `PeerCids::wf`'s (one entry at least, none below the floor), and was
proved before. What was missing is that one path never finds it taken. `stranded`'s other half, "no unused ID", does not tell the two
apart: a repeat that raises Retire Prior To to the highest ID leaves that one, used, and the connection goes on with it.

## Numbers used up

See docs/areas/cl-goneids-pn.md.

`gone_excused` asks `gone_pn::gone_else_dry` alone: a close of ours or the client's, a reset, a PATH_CHALLENGE unanswered, or a close
the acts show the reason of that may not have gone. The client's asking us to retire IDs is none of them (`lemma_retire_rejects`): with
the one path `gone_home::lemma_unretired` gives, no view of the slot was ended so. `gone_home::gone_else_home` and the ensures that fed
it are gone.

## What has and has not run (told_retire step)

Checked per module (seed 0): the modules changed in quic, quictls and shell and their direct users. `cargo test -p quic -p quictls -p shell` passes.
No crate ran whole, no five seeds, no ct-check. Red and not of this branch: `carryovers` (docs/roadmap.md, the phase row cl-asleep2 names no
ancestor commit), `doclint` (docs/crypto-binary-audit.md and old RCAs).

## The merged step (numbers used up)

Checked per module (seed 0): quic `api_spec::numbered`, `api_spec::ld_acked`, `conn::tx_collect`, `streams::hist`; quictls `ends`, `api_spec::qs_nums`,
`api_spec::qs_step`, `compose`, `qsg::ops`, `qsg::worn`, `api`, `resets`, `shut`; shell `gone_pn`, `gone_idle`, `gone_home`, `blind_gone`, `act_ok`.
`cargo test -p quic -p quictls -p shell` passes. No crate ran whole on the merged tree, no five seeds, no ct-check.
Not of this branch: the subagent's whole-shell run had `home_crypto.rs:835` fail a precondition, as it does on the base.

## Merged with phase-cl-gone at 23396c974

Two conflicts: `gone.rs` (both additions kept) and `shut_ticks.rs` (the base's split of `lemma_idle_unit` taken, mine dropped). One break:
`gone_kept::lemma_drained_step`, new on the base, now requires the old slot's stash on its path. Red here and on the base alike: `proof-callers`
(three born lemmas), `sc_conn_view --check` (`conn_step.rs`, `bridge.rs`), `carryovers`.
