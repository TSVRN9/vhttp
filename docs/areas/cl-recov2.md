# cl-recov2: paths, recovery's acts, used-up keys, of the server's own lives

Goes on from [cl-recov](cl-recov.md). Rows B6, B7, B8, D4 and D5 of [the master theorem](../master-theorem.md).

| Piece | State |
|---|---|
| B6 the address a Handshake packet validates | settled by reading, below |
| B6 over the lives | done: `amp_kept` in `accounts_proved` (`master/limits.rs`, `attributed.rs`, `critic/amp.rs`; docs/rca/2026-12-24-amp-count-refused.md), of the lives with recovery's acts too (`blind.rs`) |
| B7, B8: `Acked`, `Counted`, `Lost`, `Persist` | open: pieces 1 to 3 of 4 done, below |
| D4 | `room_kept`: no key seals past its limit, no 1-RTT packet goes when no number is left. Of a 1-RTT key it counts the datagrams that are as long as their packets (`wired`), which every one is (`wired_ok`). `dgrams_unspent` (cl-r9): nothing at all goes once such a key still in use or the 1-RTT numbers are spent. Nor once four bytes tell no number more (`size_left`), but for a close after an ACK that came too late to be read (below; row cl-spent-ack) |
| D5 | done (cl-r9): `acts_reset` in `accounts_proved`, below; corners in row cl-reset-corners |

## B6: the address question

quic takes a Handshake packet only on the handshake's own path (`v_gate_spec`, `gate_packet`, conn/rx.rs: `path == hs_path`; an Initial likewise), so no other path can bring the one that validates it.
`path_ev_ok` says only that the path validated is the handshake's, not that the datagram came on it.

## B6: what is missing, in order

1. **quic. Done.** `conn_took_logged` says that each validation a datagram adds to a path is by a packet processed in it (`path_by.rs`, `paths_by`), however the connection ended: a Handshake packet on
   that path, or a PATH_RESPONSE with the data, on any. `lemma_validated_by` gives the packet's place in `rx_log`; `critic::lemma_datagram_validates_unasked_rejects` refuses a path validated by nothing.
2. **quictls. Done.** `conn_fed`, `feds_*` (quic `api_spec/conn_fed.rs`, quictls `feds.rs`): what a call adds to each path's history. A datagram's `Recv` is its length on its own path, a validation
   is by a packet of the log.
3. **shell. Done.** `addrs_apart` in `amp_told` (`amps.rs`): each path of a slot has an address of its own, carried over the run.
4. **shell. Done.** `lemma_amps_upto` (`amps.rs`): every datagram a life sent is within three times what the life received from that address (`recv_by`, by `World::owner`), or the address is `validated`.
5. **The statement. Decided.** `bytes_from` is wrong for a lawful server: it leaves out datagrams to an ID the client retired and to one not yet told when the clock was last read. The connection counts both, as
   RFC 9000 §8.1 asks ("all of the payload bytes received in datagrams that are uniquely attributed to a single connection"): the table routes every ID issued, retired ones too (quic `cid_route.rs`), and none is ever
   issued twice. So the limit counts, in a sum of its own (`bytes_for`), every datagram that began the connection, that names an ID drawn for it (`l.ids`) before the datagram came, or that names the client's first ID
   while no packet was opened after a Handshake packet: a connection that a Handshake packet ended keeps the first ID in the table, though the act is `Opened`. An excuse for silence (`shut_in`, `roomy`) goes on
   reading `bytes_from`, which counts less: a sum too large there would claim that the server can send when it cannot.
   What the proof needs of the table (`names_own`: the ID a datagram is routed by is one of the connection's own) rests on quic of phase-cl-quicens2, where a Handshake packet, and nothing else, takes the first ID out.

## B7 and B8: the plan

The acts `Acked`, `Lost`, `Counted`, `Persist` are to be read off the steps of the connection's recovery history (`ld.steps`). In order, each landable by itself:

1. **quic. Done** (`ld_frames`, api_spec/ld_frames.rs, in `dgram_took`). The ACK frames of the packets `took` marks, in order, are what the history's steps between two sends are by: a relation of two histories and a list of frames, threaded where
   `dgram_took` threads the CRYPTO bytes.
2. **quictls. Done** (`log_ran`, api_spec/qs_ran.rs; the calls in qsg/rans.rs). The same over the log's `Got` entries: over `receive` (its refeed too), a pump's refeed and `accept`, a connection still open took the
   ACK frames of exactly the packets entered, in order, at the datagram's time, each under the client's transport parameters as TLS had answered with them when the datagram was taken up (`ack_tp_in`). A pump
   first counts at most one packet found lost (`conn_ld_pumped`); TLS's steps and h3's pump find none (`ld_idle` in `v_fed_kept`). Not said: what a datagram that closes the connection did before it did.
3. **shell. Done** (`woven::whole`). The acts themselves, in a second list of lives beside the first and not in the lives that the inductions over the run carry: `whole` puts the acts of each recovery step (`step_acts`)
   where the step was taken. What an ACK frame decided stands right after the packet that brought it (each ACK frame's steps begin with one `Named`), a datagram sent stands right before the steps that send its packets; `seen`
   counts the acts put in too. It is a fold like `led_of`, so there is one such list. `strip` drops these acts again: `lemma_whole_same` says that the life left is the one there was, and `blind.rs` that every
   conjunct of `accounts_woven` holds of the whole lives if it does of the others; a new conjunct needs a lemma there. The rest of `accounts_proved` has its lemmas in `blind_rest.rs` (cl-stmt). `story::accounted_by` states both lists, `goes_on` that both only grow.
   A unit that ended the connection has no recovery acts: `settled` does not ask for them (`ending`). Each ACK frame has its one `Named` (`acked_by`), so no frame's acts stand at another's.
4. **shell.** `act_ok`'s arms for them, from `ld_ok`, one at a time.
   - **Done**: `decided_once` (`recovery_proved` in `accounts`): each packet acknowledged or lost was sent, in flight, and neither before; each counted one was one of the two and not counted before. `decided::agrees` is the
     invariant between the acts so far and the recovery's state after a step; quic's `ld_fate.rs` says what a step does to the packets' fates. Put a new fact of the acts into `agrees` or beside it: `lemma_judged_step` is where a
     step is read, and `judged_run.rs` carries it over the weaving and the run without a look at what it says.
     And an ACK frame received before names each packet acknowledged. quic's `ld_named::acked_by` counts the frames a history took (one `Named` each, which `ld_ack` now says) and gives each acknowledgment to the latest;
     quictls's `acked.rs` keeps it between a connection's history and its log over every call; `acked_run.rs` reads the log's frames off the acts (`told_by`) and carries it over the weaving.
   - **Open**: that this frame is one of the last packet opened (`fated` asks that; `acked_by` has it of the latest frame, the weaving must keep it); `overtaken` of a lost one; `flight_bytes`, `cc`, `rtt`, `pto_at`; that nothing decided is left undone (`settled`).

## D4: done but for one case (cl-r9, cl-spent-ack)

`sent_allowed` asks `!spent`: once an Initial or Handshake key not discarded sealed all it may, or the 1-RTT numbers are gone, or four bytes no longer tell a number, no datagram goes, of any kind.

1. **quic** (`p9c::nums_left`, in `close_tx_ok`). A datagram, of an open or a closing connection, goes only if every space in use can number a packet more, the 1-RTT space from the server's flight on. `build_close` looked only at the
   spaces it writes the close in (docs/rca/2026-12-25-close-from-a-spent-connection.md).
2. **quictls** (`qs_nums.rs`, in `tx_sealed`). Why a space is not in use: `taken_same` now has that a connection without its Initial space, and with its Handshake space, took a Handshake packet (`initial_taken`); `done_told` has that a
   complete one is so because TLS answered `Complete`. No new invariant for the second.
3. **shell** (`spent.rs`, `dgrams_unspent` in `accounts_proved`). It is carried over the run with the bytes (`sealed::went_ok`), so no induction of its own. `space_done` is `discarded`, or TLS said `Complete`: `discarded` reads TLS's
   phase now, which a message after the handshake turns from complete to failed, though the Handshake keys stay discarded.
4. **Four-byte numbers** (`past_four_bytes`: 2^31 - 1 packets past the largest acknowledged, or 2^32 with none acknowledged; `spent::size_left`). quic's `largest_acked` read off the acts, with no induction over the calls: `conn_inv` had
   that each number recovery took is one an ACK frame processed names (`named_told`, of any phase), and that an open connection's recovery took every 1-RTT one (`acks_named`, now of every space). `nums_told` says both by the log's packets
   (`largest_got`).
5. **Left**: `late_ack`, a close sent after ACK frames that came too late to be processed, row cl-spent-ack: the statement reads them and the connection need not. For a ruling.

## D5: done (cl-r9)

A `Reset` act is said at the end of the unit that took the datagram up (`exact::said_acts`), when the connection was open before it and drains after it with no close of either side (`reset_now`). It is in `said_acts` and not in `dgram_next`,
so the inductions over the acts carry it as they carry `Read` and `Reply` (`h3_told::is_said`).

1. **quic** (`rfc_resets.rs`). An ID of the client's is marked when a datagram goes under it (`mark_sent`), and `on_reset_candidate` and the table take marked ones only. `used_sent`: a marked one is in the send log. `reset_told`: the token
   came in a NEW_CONNECTION_ID frame received, for an ID sent with, that no Retire Prior To received nor RETIRE_CONNECTION_ID sent retires.
2. **quictls** (`resets.rs`). An open connection drains by `receive` or `on_reset_candidate` only for the peer's close, or for such a token at the end of 21 bytes or more. Proved from the step relations, no exec change.
3. **shell** (`client_reset.rs`). By induction over the run: each `Reset` is of this turn's datagram (`this_turns`), `reset_ok` holds of the acts before it, and no datagram is two connections'. The datagram has no `owner`: it is no packet of
   the connection's, and an owner would count it for the amplification limit; `lives::owns` exempts it and `lemma_lift_resets` proves `owned_once` of all acts.
4. **The table.** The token goes into the route table when its ID is first sent with, so `Units::transmit` ends with a poll of the CID updates (`units_g/slot_poll.rs`). RCA: docs/rca/2026-12-25-token-before-use.md.

## Since cl-slotfix (merged in phase-land-batch11)

A datagram no packet of which opened takes no address slot, so `amps.rs` needs that quic then counted nothing on its path either:
`path_by::path_held` (in `conn_took_logged` and `conn_fed`): the packets logged came on a path the connection holds, a path new to it is held, and none held is given up. `conn_fed::lemma_fed_off` turns
it into: such a datagram fed the connection nothing.
