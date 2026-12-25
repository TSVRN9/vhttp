# cl-recov2: paths, recovery's acts, used-up keys, of the server's own lives

Goes on from [cl-recov](cl-recov.md). Rows B6, B7, B8, D4 and D5 of [the master theorem](../master-theorem.md).

| Piece | State |
|---|---|
| B6 the address a Handshake packet validates | settled by reading, below |
| B6 over the lives | done: `amp_kept` in `accounts_proved` (`master/limits.rs`, `attributed.rs`, `critic/amp.rs`; docs/rca/2026-12-24-amp-count-refused.md), of the lives with recovery's acts too (`blind.rs`) |
| B7, B8: `Acked`, `Counted`, `Lost`, `Persist` | open: pieces 1 to 3 of 4 done, below |
| D4 | `room_kept`: no key seals past its limit, no 1-RTT packet goes when no number is left. Of a 1-RTT key it counts the datagrams that are as long as their packets (`wired`), as `dgrams_sealed` does: quictls passes over a 1-RTT packet at the limit, and the log still names it (mm-logged-unsent). Open: that nothing at all goes once a key or the numbers are `spent` (below; row mm-spent-silent) |
| D5 | open: the server's own lives have no `Reset` act (below; row mm-client-reset) |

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
   conjunct of `accounts_woven` holds of the whole lives if it does of the others; a new conjunct needs a lemma there. `closes_known`, `errors_end`, `keys_in_use` and `gens_led` (cl-tlsens3) have none yet: row mm-woven-rest. `story::accounted_by` states both lists, `goes_on` that both only grow.
   A unit that ended the connection has no recovery acts: `settled` does not ask for them (`ending`). Each ACK frame has its one `Named` (`acked_by`), so no frame's acts stand at another's.
4. **shell.** `act_ok`'s arms for them, from `ld_ok`, one at a time.
   - **Done**: `decided_once` (`recovery_proved` in `accounts`): each packet acknowledged or lost was sent, in flight, and neither before; each counted one was one of the two and not counted before. `decided::agrees` is the
     invariant between the acts so far and the recovery's state after a step; quic's `ld_fate.rs` says what a step does to the packets' fates. Put a new fact of the acts into `agrees` or beside it: `lemma_judged_step` is where a
     step is read, and `judged_run.rs` carries it over the weaving and the run without a look at what it says.
     And an ACK frame received before names each packet acknowledged. quic's `ld_named::acked_by` counts the frames a history took (one `Named` each, which `ld_ack` now says) and gives each acknowledgment to the latest;
     quictls's `acked.rs` keeps it between a connection's history and its log over every call; `acked_run.rs` reads the log's frames off the acts (`told_by`) and carries it over the weaving.
   - **Open**: that this frame is one of the last packet opened (`fated` asks that; `acked_by` has it of the latest frame, the weaving must keep it); `overtaken` of a lost one; `flight_bytes`, `cc`, `rtt`, `pto_at`; that nothing decided is left undone (`settled`).

## D4: what is left

`sent_allowed` asks `!spent`: once an Initial or Handshake key not discarded sealed all it may, or the 1-RTT numbers are gone, or four bytes no longer tell a number, no datagram goes, of any kind. In order:

1. **quic.** `conn_step_poll_transmit` has it of an open connection and a `v_live` space at `pn_end`. Needed of a closing one too: `build_close` gives up when one of `close_spaces` has no number, which is every live space
   before the handshake is complete and the 1-RTT one after; before it, an open 1-RTT space (`v_tx_live`) is not looked at. And the same for `v_no_pn`'s other half (`pn_len_ok`), which `next_pn_len` tests.
2. **quic, quictls.** Why a space is not `v_live`: Initial only once a Handshake packet was processed or the handshake is complete, Handshake only once it is complete (`Connection::spaces_kept`, private, has it while open).
   A closing connection keeps its spaces. And complete only if TLS's run over the log is.
3. **shell.** `!discarded` of the acts gives `v_live` (`told_by`, as `numbers.rs` and `heard_fold.rs` do for the rest); `sealed` is at most the numbers used (`numbers.rs`); `top_named` is the largest acknowledged (`acked_run.rs`).

## D5: what is left

`exact::dgram_next` puts no act for a datagram routed as `SpecRoute::Reset`, nor for one whose first packet did not open and whose last 16 bytes ended the connection (`pipe_step`'s tail). So `reset_ok`, which says that only a token of the
client's makes a `Reset`, holds of the server's own lives for want of one, and the life of a connection that the client reset does not say why it ended. In order:

1. **shell.** `Act::Reset { at }` in `exact`: the connection was open before the datagram and is draining after it, and its log is as it was. The inductions over the acts take it as they take a `Tick`.
2. **quictls.** Of such a step: the datagram's last 16 bytes are a token `v_reset_matches`, and it is 21 bytes at least.
3. **quic.** A peer ID's entry with a token came in a NEW_CONNECTION_ID frame received, and it goes when its RETIRE_CONNECTION_ID is due or the client says so (`we_retired`).
4. **The question of "used".** quic marks an ID used once a path holds it; `is_reset_to` asks for a packet sent with it, as RFC 9000 §10.3.1 does ("MUST NOT check for any stateless reset tokens associated with connection IDs it has not
   used"). Between the two is an ID given to a path to which nothing went yet. The code is what should change: `on_reset_candidate` should pass over an entry with which no packet was sent.

## Since cl-slotfix (merged in phase-land-batch11)

A datagram no packet of which opened takes no address slot, so `amps.rs` needs that quic then counted nothing on its path either:
`path_by::path_held` (in `conn_took_logged` and `conn_fed`): the packets logged came on a path the connection holds, a path new to it is held, and none held is given up. `conn_fed::lemma_fed_off` turns
it into: such a datagram fed the connection nothing.
