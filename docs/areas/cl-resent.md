# cl-resent: rows mm-resent-acked and mm-reset-through (`act_ok::frame_left`, the master theorem's premise `acts_allowed`)

RFC 9000 §3.3: a sender MUST NOT send a STREAM, RESET_STREAM or STREAM_DATA_BLOCKED frame for a stream in a terminal state. `frame_ok` says it with
`all_through` (acknowledged), with no `Counted`. Ruling: the statement stays as it is. A frame polled between the arrival of an acknowledgment and the
time loss recovery takes it in is the server's fault, to be fixed in the server, not excused.

## Done
- quic keeps account of what was in flight at a reset (`after_reset.rs`): a reset part ends in `ResetRecvd` when all came through and owes no
  RESET_STREAM (docs/rca/2026-12-28-reset-after-all-acknowledged.md).
- A reason read in a request resets only to give up the answer (`aborted.rs`).
- Of every life, whatever address its client is on, no datagram says again what recovery had taken the acknowledgment of (`linked_all.rs`):
  `lemma_linked_upto` (every open connection's acts are linked to its recovery history, one-address or not), `lemma_hushed_upto` (and so is hushed
  every `Sent` act, of a connection that closed mid-transmit too).

- `frame_left` and `packet_left` are gone. A transmit unit says that loss recovery's queue of its connection is empty (`theorem::unit_turn`:
  `queue_counted`); `linked` says that each 1-RTT packet taken from the queue is counted (`home_lasting::counts`), so each acknowledged one is
  (`lemma_acked_counted`); frames of streams are in 1-RTT packets alone (`linked_all::lemma_streams_late`, from recovery's records and `all_low`).
  Then `all_through` of a STREAM frame's stream gives `told_first` (`cut_let::lemma_stream_let`), and `counted_on` of a RESET_STREAM's holds.
  Both rows are closed (docs/rca/2026-12-28-acknowledged-and-not-yet-counted.md).

## mm-quits-settled, taken over from cl-quits (merged at a158e5dd2)

Half (1), a clock read where `shut_ticks::went_silent`: nothing proved yet. The plan found:

- `token_came` is in the clause only because the logs say "a datagram ends in a token" and not that it reset anything. Of the view where a connection
  left `Open`, a call is exact (`quictls::ends::call_over`): it drains by the peer's close or a token, or is over by a retiring frame, numbers used up,
  or a timer. So by recursion on the views, a `Draining` or `Closed` view has the peer's close, a close of ours, an `Act::Reset`, a retiring frame,
  numbers used up, or an earlier view that was `Closing` or that a timer ended. All are proved in `shut_ticks` but the retiring frame.
- The one fact missing: a connection that goes from `Open` to `Draining` without the peer's close has no close of its own (`quietness`), so that the
  life says `Act::Reset` (`drain_told`). `quictls::resets::lemma_reset_quiet` has it for a reset candidate. For a datagram it is proved only where
  nothing of it opened (`lemma_receive_resets`); the clause added to `lemma_drained_pass` ran over the cap. Open: a datagram whose first packet fails
  and ends in a token, with a later packet that opens and closes: `on_reset_candidate` then drains a `Closing` connection.
- Left after that: `told_retire` (needs the quic invariant that no path was removed, docs/areas/cl-quits.md) and the numbers of the long spaces.

## The clock read of a silent end: open at one datagram

`cl-resent-wip/silent-end-by-why.patch` (on 9ab8184f4's parent) judges such a clock read by why the connection ended (new `shell/shut_why.rs`: from
the view where it stopped being open), so that `went_silent` would no longer need `token_came`. All of it proves but one case, and `went_silent` is unchanged.

The case is one datagram: a packet of it has the server close (Open to Closing, CONNECTION_CLOSE owed, none sent) and its last 16 bytes are a token of the
client's. `on_reset_candidate` then drains it. That no CONNECTION_CLOSE goes out is right (RFC 9000 §10.3.1 MUST), so this is no server fault. But the
connection is not `quictls::resets::quiet` (it records a close), so `exact::reset_now` is false, the life says no `Reset`, and no view shows why it ended.
To close it: `reset_now` asks Draining and not `peer_closed`, and quictls gives `reset_told` there too. quic's `lemma_reset_told` asks Open, as `q_tied` is
kept only of an open connection (`rfc_conn.rs`), so it needs the token followed from the state before the datagram. close-resets has none of it (2026-12-28, its tip 2f8e7aac9).

What the proof needs: the drained connection `n` is `reset_told` of the token `t`. The state `o` before the datagram is open, so `lemma_reset_told` holds there if `o`
matches `t`. Then (a) an ID marked used after the datagram was marked in `o` (nothing is sent in between, and a new ID is unmarked), and (b) no
`NEW_CONNECTION_ID` processed before the close retires it past what the record holds (`largest_rpt_spec() == told_prior` is part of `q_tied`, which a closing
connection need not keep). Neither is stated of the receive path today. Merge phase-cl-close-resets first: it changes `resets.rs` and uses `reset_now` in
ensures (conflicts in `conn_vocab/sat.rs`, `conn/tx_went.rs`, `carryovers.tsv`).

The rest of `mm-quits-settled` (`Opened` with only closes behind it) is being done on phase-cl-quits.

## Handover of 2026-12-28 (checked at 401608ff7)

`frame_left` and `packet_left` are gone, with lostq's drain ahead of each transmit merged. `quick.sh` passes on the changed shell modules and their users
and on the modules the merges of cl-quits and cl-lostq brought in, but `shell/ran_out` (from cl-quits, unchanged here): Verus crashes there on a `hide`
that reaches nothing and one proof is over the rlimit. phase-cl-quits deletes that file at 6363c79c6.
