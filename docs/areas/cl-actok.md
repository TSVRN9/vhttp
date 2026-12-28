# cl-actok: every act of a life is allowed (`master::act_ok`)

`life_ok` of every life, one lemma for each arm of `act_ok`, then by cases (`act_ok::lemma_life`). What an arm asks and no conjunct of `accounts_proved` or `recovery_proved` gives is named in a `*_left` predicate of crates/shell/src/act_ok.rs, and nothing else is: an arm is done when its `_left` is true.

| File (crates/shell/src) | What it proves |
|---|---|
| act_ok.rs | the arms, the cases, what is left |
| sent_known.rs, sent_from.rs, sent_ids.rs, sent_order.rs | of each frame sent: known to the lives, from which call, which connection IDs, in which order |
| sent_shut.rs | nothing goes after the client's reset, only closes after its close, and those only for an error that came before it (`theirs_last`, theirs.rs) |
| news.rs | a datagram elicits an ACK, only closes, or acknowledges an ack-eliciting packet that came since the last ACK of its space (RFC 9000 §13.2.1) |
| born_on.rs | no connection begins once the server was asked to stop |
| kept_paths.rs | no life has `Dropped`: every path a connection ever had is there at every view (mm-dropped-act) |
| echoes.rs, amps.rs (quic api_spec/chals_by.rs) | each PATH_RESPONSE answers a PATH_CHALLENGE that came from the address it goes to, and none twice (RFC 9000 §8.2.2, `master::echoes_kept`): quic counts the challenges of a path's history by the packets it processed |
| asks.rs | each PATH_CHALLENGE has data drawn for it alone (RFC 9000 §8.2.1, §13.3, `master::asks_anew`) |
| goaway_sent.rs | our control stream goes on past its SETTINGS only after a clock read that came after the stop (RFC 9114 §5.2, `frame_ok`) |
| `aborted.rs` | why each RESET_STREAM and STOP_SENDING was sent (RFC 9114 §4.1, §4.1.1): the client's own frame, what HTTP/3 has read of the request (`h3_seen`), or a GOAWAY that turned it away. quic has the reason by what HTTP/3 has read (`h3s_whyread.rs`), at the state right after the datagram (quictls `hearing.rs`). A request is cancelled only for a response that was refused, past the client's limit, with nothing answered (`over_there`, by not_cut.rs and quictls `talked::kept_silent`). The client's STOP_SENDING for a stream that is no request ends the connection (quic rfc_stops.rs, quictls `hearing::stops_asked`): of ours only the control stream can be made (`stream_id::OPEN_UNI`) |
| `one_id.rs` | no NEW_CONNECTION_ID gives an ID under two numbers, or the one of our long headers and parameters again (RFC 9000 §5.1): all of a life's packets take their IDs from one list with no repeats |
| `ids_count.rs` (quic api_spec/ids_held.rs) | a client given one more of our IDs holds no more than its active_connection_id_limit (RFC 9000 §5.1.1): quic keeps the IDs in use within it, each one no longer in use was retired by a frame that came, and a datagram gives only IDs in use |
| home_retires.rs (quic api_spec/ld_rets.rs) | a RETIRE_CONNECTION_ID is held back only while twice our limit of others are in packets neither acknowledged nor lost (RFC 9000 §5.1.2, `retires_out`): quic keeps that each one it counts as not acknowledged is in a packet in flight, or in one whose report waits (`rets_flying`) |
| `credit_open.rs` (quic rfc_close.rs `credit_asked`) | a MAX_STREAM_DATA goes only for a stream that a frame of the client is on (RFC 9000 §3.2): quic owes a stream more credit only once bytes of it were read |
| `heard_again.rs` (quic conn_fed.rs `close_polled`, `conn_owed_kept`) | a close goes again only for a datagram of the connection's that came since the last (`closes_kept`): a closing connection owes it again only to bytes on a path it has, and a poll pays what it sends |
| `close_said.rs` | `close_ok` of every CONNECTION_CLOSE: its reason is one an RFC gives (`closes_known`), nothing was passed over for it (`timely::all_prompt`: every datagram goes out at once with what the life took in since a moment with nothing to end it), and it is the one given before. An APPLICATION_ERROR stands for one code of HTTP/3's, the one of every close before it (`codes_said`): the connection records one code (RFC 9000 §10.2.1, §10.2.3) |
| `refused_when.rs` | a packet is refused only while the connection is up, and one a life (`master::still_up`) |
| placed.rs, stand.rs, when_came.rs | where a datagram's acts stand in the life, and the time of the clock before them |
| probe_owed.rs, probe_at.rs, pathed_probe.rs | a packet given up made room for a probe still owed: over one unit, and at every view; the `Act::Path` of a client that moved owes none and pays none |
| home_lasting.rs | persistent congestion is counted once for two packets, from quic's `ld_anew::theorem_batch_unbroken` |
| home_fits.rs, fits_run.rs, stay_sent.rs | of a client that stays at one address: every datagram goes on the current path and fits its window and the burst limit, or is a probe |
| burst_run.rs (quic ld_marks.rs, quictls went.rs) | of such a client: the acts count no more of a burst than quic does (RFC 9002 §7.7), for where quic starts its count again an act starts theirs |
| room_told.rs (quic conn_counted.rs, quictls polled.rs) | a small datagram with a path frame goes only where quic's own count of the path has no room for 1200 bytes, and that count is no less than what came from the address in datagrams that opened (RFC 9000 §8.2.1) |
| keys_live.rs (quictls tls_broke.rs `unbroken`) | a packet opened is of a space whose keys the packets before it left in use (RFC 9001 §4.9.1, §4.9.2, `keys_gone`, MM-195); of a packet refused: refused_when.rs |
| late_reply.rs (quic h3s_ans.rs, quictls talked.rs `began_one`) | no `Reply` comes for a request in whose bytes an earlier clock read had found a stream error (RFC 9114 §4.1.2, MM-193) |
| shut_ticks.rs | of such a client: a clock read after the connection closed for a reason, in the middle of a packet, may come though the packet's ACK frames were not acted on (`master::shuts`) |
| hushed.rs (quic ld_reported.rs) | of such a client: no STREAM frame begins with what an acknowledgment taken in had |

Three clauses that refused a lawful server, corrected: docs/rca/2026-12-26-second-packet-refused.md, docs/rca/2026-12-26-first-close-refused.md, docs/rca/2026-12-26-equal-draws-refused.md. A fourth by a ruling, MM-197 (row mm-burst-pump). Two bugs found and fixed: docs/rca/2026-12-25-probe-behind-another.md, docs/rca/2026-12-25-burst-for-nothing-lost.md.

Ruled on 2026-12-26: mm-id-twice, mm-id-chain, cl-spent-ack and dq-migrate-zero-cid, closed (docs/rca/2026-12-27-ids-and-numbers-refused.md, docs/rca/2026-12-27-empty-id-not-followed.md); mm-resent-acked, closed for STREAM frames; its RESET_STREAM half is a gap in quic (row mm-reset-through). mm-persist-all, done but for its converse; mm-path-room, done where the acts have not validated the address (`full_fits`, docs/rca/2026-12-27-path-size-refused.md).

Rows: mm-path-window (since the path answers take of the probes' records), mm-reset-through, mm-persist-all, mm-rec-acts, mm-rec-paths, mm-path-act (closed: refusals-why, mm-late-reply, mm-close-road, audit-late-initial, mm-resent-acked, mm-dropped-act, mm-credit-opened, mm-burst-pump, mm-id-chain), mm-path-room, mm-quits-settled; of `Gone` e5-deadlines; of the waits (`act_ok::slept_well`) cl-fed-duties, mm-ended-owes and mm-rec-paths.

## Stopped 2026-12-28, 05:50 UTC (usage limit)

**Merge b1f7b435c, not what comes after it.** The commit after it is work in progress: `crates/shell/src/sized_since.rs` is not all proved.

Done, in b1f7b435c: MM-189 (`space_done`), MM-198 (a) (`held_id`), the MM-202 clause (`!all_through && !told_first`; row mm-resent-acked open again, as a server bug).

In progress, MM-203: `full_fits` counts by `bytes_since` (master/limits.rs) every datagram that names the connection, from the first that opened on; one of a turn whose draw left no fresh IDs does not count (`poor_turn`, `few_there`, master/progress.rs), nor one that names an ID the client may no longer use (`names`). Proof: sized_since.rs. In the last finished check (seed 0; that file alone) 26 passed and 7 failed: `lemma_slot_there`, `lemma_dgram_sized`, `lemma_life_sized`, `lemma_counted`, `lemma_moved_its`, `lemma_one_its`, `lemma_taken_in`, six of them by rlimit; `lemma_all_its` and `lemma_now_its` were over 8M. More hides and a split (`lemma_delivered`) were written since and are not checked. act_ok.rs, sent_from.rs and room_told.rs are changed for it: in an earlier run of sized_since, room_told and sent_from the only failures were in sized_since; act_ok and critic::fixed were not run.

Next steps:

1. sized_since.rs: `addrs_apart` is in amps.rs and in slot_paths.rs; `lemma_slot_there` has to say it of the one that `lemma_room_chain` asks for. Then the costs.
2. Check shell/{room_told,sent_from,stay_sent,act_ok,critic::fixed}; a critic lemma that a discarded datagram since the first that opened gives room; the row MM-203 in docs/master-theorem.md, docs/rca/2026-12-27-path-size-refused.md and the row mm-path-room, which all still name `bytes_opened` or `lemma_lift_sized`.
3. MM-198 (b): the address groups an ID went to are no more than the numbers that gave it. quic keeps no history of paths by number, so it needs a new ghost invariant.
4. mm-resent-acked, in the server: no stream data goes while loss recovery still has acknowledgments to take in. The close-acts session holds mm-reset-through (a fix is committed there, unfinished), mm-path-room, mm-persist-all and mm-path-window; here stay mm-quits-settled and the rulings on MM clauses. e5-deadlines is nobody's.
5. The merge of phase-srv-int (34 files conflict) is not begun.
