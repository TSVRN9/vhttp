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

## The token's datagram is no excuse (`went_silent`)

`shut_ticks::token_ended` is gone: a clock read after the client's Stateless Reset is no longer let off because a datagram ended in a token.
A drain by token from an open connection is one of two. The token is still one to take (`reset_told`), and the life has the `Reset`
(`exact::reset_now`, whether the datagram had the server close or not). Or it is not, and then a frame of the datagram's own last packet told us
to retire its ID, which `told_retire` names. A connection that was closing is judged by the earlier view, as before.

| What | Where |
|---|---|
| A candidate that drains says what the logs hold of its token | quic `rfc_resets::token_held` in `reset_so`, proved in `conn/api_impl.rs` |
| Held and not to be taken: the last packet retired it | quic `rfc_resets::lemma_held_retired` |
| The same over `receive` and the reset unit | quictls `resets::drained_by` |
| The `Reset` act for a datagram that closed and was the reset | shell `exact::reset_now`, `drain_told::lemma_reset_at_unit`, `shut_why::drained_unsaid` |

The server is unchanged, so no order change and no RCA. Comparing the token before the packets were processed would have drained a connection
before the datagram's bytes were counted on its path, which `pipeline::receive`'s ensures forbid (RFC 9000 §8.1).

`shut_why::gone_for` names a retirement by the last packet alone (`retired_last`), which a later view keeps; `gone::retire_end`'s second path
is carried over a send of a closed connection (`drain_told::lemma_retired_send`).

### What the merges needed, and what is red

`drained::mute` is a draining or closed connection, which may keep a close (as `ebb36a32c`), and `refused_when` shows by the order of the acts
that no packet is refused behind a reset (as `16ffc1251`). `gone_home`, `home_reset` take `5a3fa5aa2`. `gone_pn::lemma_dry` and
`own_reset::lemma_own_unit` were over the rlimit on the merged tree and are in lemmas of their own, their statements unchanged.

Red, from `phase-cl-gone`: `proof-callers` finds `quictls::lemma_born_rtt`, `shell::lemma_born_kept_view` and `shell::lemma_born_pto`
uncalled (the born-closed half of `cl-gone.md`); listing them would raise `MAX_UNCALLED`, which is the merge's. `check-quotes` reports 19
quotes that leave out their scope. Changed modules and their users were checked on seed 0 only.
