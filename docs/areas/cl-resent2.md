# cl-resent2: row mm-quits-settled, the second half (premise `acts_allowed`)

Takes over cl-resent (its note and patch: docs/areas/cl-resent.md), with cl-quits and cl-close-resets merged.

## Done: the token excuse of a silent end

`shut_ticks::went_silent` had `master::token_came`: any datagram before the clock read that ended in a token of the client's. It has
`shut_ticks::token_ended` now: the acts have no `Reset`, and nothing of an open connection comes after that datagram (`none_after`). A clock
read is judged by why the connection ended (`shut_why::lemma_gone_why`, by recursion on the views), and every other ground is proved.
`master` is unchanged; the premise asks less.

## Left of the clock reads

1. One datagram: a packet of it has the server close (CONNECTION_CLOSE owed, none sent), and its last 16 bytes are the client's token. The
   server does right (RFC 9000 §10.3.1 MUST). `exact::reset_now` asks `quictls::resets::quiet`, so the life has no `Reset`. To put one there,
   `reset_told` is needed of the connection after the datagram, and `rfc_resets::lemma_reset_told` needs `q_tied`, kept only of an open
   connection. Following the token from the state before the datagram is not enough: `reset_by` asks `s >= told_prior` of all frames
   received, which the datagram's own packets add to.
2. `told_retire` and packet numbers used up (docs/areas/cl-quits.md, cl-resent.md).

## Left: an `Opened` behind the packet that ended the connection (`quits_told::shut_in`)

The unit of a datagram that ends its connection is added by `woven::whole_one` with no step of recovery, so what an ACK frame of an earlier
packet of that datagram decided is not done in the acts. Weaving it as `end_ld` does for a transmit needs the history of loss recovery up
to the ending packet, and every fact of it from quic up is stated of a connection open after the call (`quictls::qsg::went::heard_on`,
`conn_ran`). Not started.

## Handover of step 1 (2026-12-29)

Checked: `quic` (seed 0, whole, after the merges; its one failure fixed and its module rechecked), `quictls` and `shell` (whole, seed 0;
every fn verifies), `shell/units_g::transmit` and `shell/gone_first` (module) after the last changes, `cargo test --workspace`, the cheap
gates. Seeds 1-4 not run.

Fixed after the merges, each a proof broken by one branch's change meeting another's: `rfc_resets::lemma_held_same`; the counted step's
case (`qs_count_step`) in `lemma_went_count`, `lemma_spoke_step`, `lemma_whole_step`, `lemma_rest_step`, `lemma_key_step`, `lemma_left`;
the transmit that ends its connection in `linked_all` (`lemma_hushed_ended`), and in `paths_burst`, `paths_kept`, `gone_first` as
phase-cl-quits has it (10c8249e6, 235d8dc74); cl-lostq's `lemma_wf` for the ring (08c5278f4).

Left for the merge:
- `rfc-quantity` fails: `quic::api_spec::pipe_step::allowed_accept_err` changed since its vouches were reviewed (from a merged branch).
- `requirements.sh` cannot walk the ratchet in a shallow clone.
- Over 8,000,000 in the merged tree (all verify; rlimit 4): `gone_first::lemma_run_first` 8.84M, `answers::lemma_answered_unit` 8.60M,
  `ending_home::lemma_ending_split` 8.50M, `answers::lemma_lift_answered` 8.21M, `UnitsG::drain_unit` 8.10M,
  `replies::lemma_work_nearer` 8.10M.

## After the handover: close-resets merged, the two cases read again

`origin/phase-cl-close-resets` ab8041aeb is merged (92f6a9626); `quic/rfc_resets`, `shell/own_reset`, `reset_out` and `resets_left`
verify on seed 0 (module runs; not a `Ready`). Not merged: newer `phase-cl-quits` (8cefd19d8, with `phase-srv-int` 877ec2d17).

- Case 1 needs a `Reset` act for a connection that drains with its close kept (`exact::reset_now` asks `quiet`), or the reason of that
  close said outside `Closing` (row e5-deadlines (3)). The first asks `master::reset_ok` of the acts, whose ID must be sent to and not
  retired; `quic::rfc_resets::lemma_reset_told` gives it of an open connection (`q_tied`), and the server looks at the token after the
  datagram's packets, when the connection closes already. Both ways are quic and quictls work; neither is started.
- Case 2 is `woven::whole_one`'s datagram unit (cl-quits' step 3 wove the transmit only). Excusing only an `Opened` of the ending
  datagram would not do: as read, a later datagram to the closing connection gives an `Opened` that finds the same gap.
