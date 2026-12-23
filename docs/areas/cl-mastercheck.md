# cl-mastercheck: the critic of the master theorem

Is the statement `Server::turn` proves enough to conclude "this server follows the RFCs, within bounds"? Each finding is a
Verus lemma in `crates/shell/src/critic/`: a history the statement accepts and should not (or the reverse).

## How a finding lives

1. Open: a lemma shows the bad history accepted; `critic::lemma_open_findings` calls it.
2. Fixed: the fix makes that lemma fail to verify. It goes, and a `*_rejects` lemma over the same history takes its
   place, so the hole cannot come back.

## Findings against `theorem::server_ok` and `Server::turn`

| id | What the statement allows | Lemma | RFC | State |
|----|---------------------------|-------|-----|-------|
| MC-1 | No unit is ever obliged to run (no timer, pump or transmit): after any history the server may stop for good, its connections left as they are, and take only datagrams it may refuse. | `silent::lemma_stop_dead`; `lemma_silent_deaf` and `lemma_silent_turn` now need a ground to refuse each datagram (MC-4) | 9000 §13.2.1, 9114 §4.1 | open here; `master`'s `asleep_ok` and `received_ok` have it |
| MC-2 | The first view was free: with invented reset tokens not even Version Negotiation was owed. | `runs::lemma_vn_unanswered_rejects` | 9000 §6.1 | fixed, e8812ebe |
| MC-3 | A datagram's and a unit's time was unrelated to the clock. | `random::lemma_off_time_rejects`, `lemma_free_time_rejects` | 9000 §10.1 | fixed, e8812ebe |
| MC-4 | Every client's first Initial could be refused without reason. | `frames::lemma_refusal_needs_no_reason_rejects` | 9000 §5.2.2 | fixed on phase-cl-stage: `accepted_ok(.., None, ..)` holds only on a ground of `allowed_accept_err` |
| MC-5 | A timer or pump unit could give its connection any peer addresses. | `frames::lemma_readdress_rejects` | 9000 §8, §9 | fixed, e8812ebe |
| MC-6 | A clock could run back and the backlog vanish: fixed, e8812ebe. Left: a unit may set its own slot's timer and memory, and `size`, to anything. | `random::lemma_off_time_rejects`; `frames::lemma_timer_unwinds` | - | partly open |
| MC-7 | The cost bound is a constant of about 1.4e17 ticks (over 4 years at 1 ns); its `d` and `log n` terms are under 1/500 of it, so a turn quadratic in its bytes fits. And `n` is the number of slots (`view_ok`: `size == slots.len()`), not what the connections hold. | `cost::*` | - | open |
| MC-12 | A slot's pump may forget every request of an open connection (`qs_retire_step` never asked that the connection is closed). | `conns::lemma_retire_h3_rejects` | 9114 §4.1 | closed by phase-cl-httpgapsh: the retire keeps h3 and the requests held |
| MC-13 | The same step may replace a held request by any other. | `conns::lemma_retire_h3_rejects` | 9114 §4.1 | closed, as MC-12 |
| MC-14 | A datagram that may be a stateless reset, but is none of the client's, may leave an open connection with any keys, 1-RTT ones too (`qs_h3s_only` takes them from the state after). That it changes TLS, or skips the connection's own step, is fixed: `qs_reset_step`. | `conns::lemma_reset_swaps_keys`; `lemma_reset_swaps_tls_rejects` | 9000 §10.3.1 | partly open |
| MC-15 | A transmit unit may send nothing whatever is owed: `polled_out` is not in `unit_step`. | `conns::lemma_transmit_sends_nothing` | 9000 §13.2.1 | open |
| MC-16 | A datagram may leave any TLS state and any Initial and Handshake keys. | `keys::lemma_receive_any_tls` | 9001 §5, 8446 §4 | open |
| MC-17 | It may install any 1-RTT keys, made of no handshake, when none were held before `settle`. | `keys::lemma_receive_any_one_rtt_keys` | 9001 §5.1 | open |
| MC-18 | `poll_transmit` could close an open connection and tell nobody. | quic `conn_vocab::critic::lemma_poll_closes_silently_rejects` | 9000 §10 | fixed by 3d12e35c: `conn_tx_ended`, only when a space can number no packet |
| MC-19 | A datagram may set the next 1-RTT packet number to one already used, so a nonce is reused (`spaces` is in no frame). | `..::lemma_datagram_rewinds_numbers` | 9000 §12.3, 9001 §5.3 | open |
| MC-20 | A datagram with one authentic packet may close or drain an open connection, with any code. That it ends one without a word is fixed (`conn_rx_ended`). | `..::lemma_datagram_closes` | 9000 §10.2 | open |
| MC-9 | The randomness drawn meant nothing. Now a datagram is taken only just after a pool is drawn, and its unit runs on that pool (`unit_tied`). | `random::lemma_off_time_rejects` | 9000 §5.1, §10.3, 8446 C.1 | fixed, e8812ebe |
| MC-10 | Any response answers the next request, whatever it asked. | `http::lemma_any_response_rejects` | 9110 §9.3.1 | closed by phase-cl-httpgapsh: over the run, what a request stream was sent is nothing or the whole response its bytes are owed (`answers_ok`) |
| MC-27 | A body call that is not `Busy` could close h3 and forget every held request, other streams' too. | `http::lemma_body_forgets_requests_rejects` | 9114 §4.1 | fixed on phase-cl-stage: `held` is framed, `h3s_app_call` |
| MC-28 | h3's pump may empty the queue of responses not yet written, or put other bytes in it, and forget the requests held. What h3 emitted is exact since `h3s_pump_emits`; the queue (`pending`) is not tied to it. | `http::lemma_pump_swaps_queue` | 9114 §4.1 | open |
| MC-29 | The bytes of any STREAM frame sent could be any others of the same length. | quic `conn_vocab::critic::lemma_poll_sends_other_bytes_rejects` | 9000 §2.2, 9114 §4.1 | fixed on phase-cl-stage: `frame_written` |

MC-14 and MC-15 are steps of `unit_ok`; MC-16 to MC-20, MC-28 and MC-29 are steps of the relations it is made of, taken alone:
`conn_inv` and the server's `inv` hold of the real server but are not in `server_ok`, so they do not help its reader.

Read, not yet lemmas:

- MC-8: `server_ok` hides its run in an existential, chosen anew at each turn: nothing says a later turn's run extends an
  earlier one's, and `timers_armed`, `woke_ok`, `mem_len` speak of the closed `Server::view`, not of that run.
- MC-11: memory (`MEM_TOTAL`) and cost are `turn`'s ensures and not `server_ok`'s; `MEM_TOTAL` is
  102 * 25.4 MB + 16 MB, about 2.6 GB.
- MC-21, HTTP: received STREAM bytes are tied to the events by
  size only; an h3 error need not close, nor with the right code; no SETTINGS is ever owed (RFC 9114 §6.2.1);
  `valid_response_f` allows upper-case names, a final 1xx and content in answer to HEAD (RFC 9114 §4.2, RFC 9110 §9.3.2).
- MC-22, QUIC: `conn_inv` is not in `server_ok`, so nothing limits what is sent before validation or beyond the
  peer's flow control (RFC 9000 §8.1, §4.1); authentic packets may be ignored; no loss is ever repaired (RFC 9002 §6.2).
- MC-23, TLS: the certificate chains reach no connection's relation; a bad Finished need not close, and 1-RTT may turn
  complete without one (RFC 8446 §4.4.4).
- MC-24, outside the proof (`crates/os`), each with a carryover row: `mc-os-scope` (link-local clients cannot be
  answered), `mc-os-local` (a wildcard bind may answer from another address), `mc-os-log` (a blocking log, a spin on a
  failing socket).
- MC-25, load: 64 spoofed Initials (`RETRY_THRESHOLD`) refused everyone else. Since 1c13ba54 a Retry is owed from 8 handshakes
  on (`initial_ok`), so by reading a spoofed address no longer takes a slot from there; no lemma.
- MC-26, witnesses: no lemma shows that `accepted_ok(.., Some(q), ..)` holds of anything (`sat_qs_accept` refuses, and
  `sat_qs_receive` holds no key), so a contradiction in the accepting branch would go unseen by the proof. What says it
  can be met is the shipped server run by rustls in `respond_g.rs`: a run, not a proof.

## Findings against `master::master` (statement at b6a5faba; `turn` ensures its clauses T1, F and G)

Open, each with a lemma `critic::lemma_open_findings` calls (`critic/account.rs`, `acts.rs`, `stuck.rs`, `busy.rs`, `drops.rs`):

| id | What the statement allows | Lemma | RFC |
|----|---------------------------|-------|-----|
| MM-10 | The measurements `r` are anyone's: zeros meet F and G. About the server only through `turn`'s `res()`. | `lemma_free_measurements` | - |
| MM-60 | What is left of it: the client probes from a second address and left us no ID to send there. The answer may not go, and the server may not wait while it owes one, if its own path has room. (The client's move without an ID is fixed: `mute`.) | `stuck::lemma_no_wait_probed`, `lemma_no_answer` | 9000 §9.5 |
| MM-62 | Verus knows nothing of what a literal `b"GET"` holds, so nothing proved said that a request h3 decodes is one the handler serves. Fixed for the handler (`handler::lemma_methods`, by arrays of characters). Open for `H3_ALPN` (quic/conn) and the `LABEL_*` of quictls/keys.rs: readable, but no proof can compare them with RFC 9001 A.1's bytes. | `handler::lemma_methods` | - |
| MM-63 | Ours does not meet it: it keeps four PATH_RESPONSEs for an address (`MAX_RESPONSES`) and drops the fifth challenge of a turn, while the statement, as the RFC, has every one answered. quiche keeps a few too. | `stuck::lemma_no_wait_probed` | 9000 §8.2.2 |
| MM-68 | Closes have no limit: one without padding does not count for the window or the burst, and nothing ties it to a packet received, so a server may repeat it to a validated address without end. By reading, the reverse too: nothing asks for the close again when the client, who lost it, goes on sending. Ours keeps to three times the bytes received (`Lifecycle::may_send_close`). | `drops::lemma_closes_unlimited` | 9000 §10.2.1 |
| MM-69 | Too strict: a server may not abort reading (STOP_SENDING) a unidirectional stream of unknown type, one of the two choices RFC 9114 gives. By reading, `may_close` also lacks the PROTOCOL_VIOLATION for a PATH_RESPONSE that answers no challenge (9000 §19.18), and `confirms` resets window and round trip for a change of port alone, which 9000 §9.4 excepts; nor may a server mark packets lost in place of a probe (9002 §6.2.4, MAY). Ours does none of these. | `drops::lemma_unknown_stream_kept` | 9114 §6.2 |
| MM-70 | Asked to stop, a server may close every connection at once with H3_NO_ERROR and no GOAWAY, so that a client cannot tell which of its requests were acted on. By reading, no GOAWAY is ever owed (`owes_stream` ends stream 3 at the SETTINGS). Ours sends it before the end (`part_call`). | `drops::lemma_stop_without_goaway` | 9114 §5.2 (SHOULD) |
| MM-71 | The client's control stream and QPACK streams may fill their window and never get more: `owes_credit` asks for MAX_STREAM_DATA on request streams alone. Ours gives it on every stream (`poll_credits`). | `drops::lemma_uni_credit_never` | 9000 §4.2 |
| MM-72 | The transport parameters are the configuration's, and nothing is asked of those: with fewer than three unidirectional streams, or none, no client can speak HTTP/3 and the statement holds. Boot asks for three (`local_tp_ok`). | `drops::lemma_no_uni_streams` | 9114 §6.2 |
| MM-73 | Too strict, and **ours does not meet it**: to a client whose SETTINGS_MAX_FIELD_SECTION_SIZE is smaller than the response's header section ours sends no response but RESET_STREAM and STOP_SENDING with H3_REQUEST_CANCELLED (quic test `response_over_peer_limit_cancels_request`). `frame_ok` refuses the reset, and `asleep_ok` owes the response. | `drops::lemma_cancelled_for_size`, `lemma_owed_whatever_size` | 9114 §4.2.2 |
| MM-74 | `moves` is met by one clock read, of the 1024 (times `rounds`) after the debt, at which the duty is not owed, and what cannot go at that moment is not owed. So a server may leave request 0 unanswered for ever while the client makes others: one of their responses half sent (`clogged`) once in each stretch is enough. HANDSHAKE_DONE, resets, retirements, credit, path answers and lost stream bytes may be kept for ever by a server that fills the window with other data once in each. `asleep_ok` has the same exception, so a sleep at that moment is allowed too. A way out: count the clock reads at which the duty is owed, not the stretch, and allow at most the bound of them until it is met. | `busy::lemma_excused_by_others` | 9114 §4.1, 9001 §4.1.2 |
| MM-75 | Too strict: a duty that comes back is one duty. A client that sends the same PATH_CHALLENGE data in every packet is answered each time one turn later, and after 1024 busy turns the server is refused, for the count is never even at a clock read; by reading the same goes for `Credit` (spent as fast as it is given) and `Probe`. A client can do this to any server. The index should say which: the n-th answer to `x`, credit past byte n, the n-th probe. | `busy::lemma_answered_late_refused` | 9000 §8.2.1, §8.2.2 |
| MM-76 | Too strict, and too weak. CRYPTO data past the end of a level TLS has left MUST close with PROTOCOL_VIOLATION; no clause of `broken` or `may_close` is about it, so that close, which ours makes, is refused. A server that passes the violation over is accepted, and once TLS is handed such bytes the one code allowed is TLS's alert, 0x10a. A second ground, the same way: bytes a level left unread when TLS gave the next level its keys, as when a client sends more behind its ClientHello or its Finished. | `drops::lemma_late_crypto_close`, `lemma_late_crypto_code`, `lemma_left_behind_close`, `lemma_left_behind_passes` | 9001 §4.1.3 |
| MM-77 | The ID of our handshake packets, number 0, may be issued again as number 1: a new ID is compared with those of NEW_CONNECTION_ID frames only. Ours never does it (`fresh_pool`). | `drops::lemma_id_issued_twice` | 9000 §5.1 |
| MM-78 | A packet that holds nothing but ACKs may go while some ack-eliciting packet is unacknowledged, whether or not it acknowledges that one. So until the ACK is due any number may go in answer to one packet, past window and burst limit; one is allowed. | `acks::lemma_acks_without_end` | 9000 §13.2.1 |
| MM-79 | No `Duty` issues a connection ID, or sends one again that was lost: the client may never get a second one, and cannot move to another address with an unused ID. The good run is such a run. Ours issues and resends them. | `get::built::lemma_no_spare_id` | 9000 §5.1.1, §13.3 |
| MM-80 | A datagram from an address new to the connection (`known_addr`) need never be taken up. A client whose NAT gives it another port, or that moves, has lost its connection, though we never sent `disable_active_migration`. Ours validates the path and goes on. | `ends::lemma_move_ignored` | 9000 §9 |
| MM-81 | One close in one packet meets `Duty::Close`, whatever its kind: in a Handshake packet alone, a client that lacks our Initial cannot read it. Ours closes in every packet number space it still has. | `ends::lemma_close_unreadable` | 9000 §10.2.3 |
| MM-82 | Too strict, and **ours does not meet it**: a request that crosses our GOAWAY, on a stream at or past its identifier, may have no response (`goaways_ok`) and is owed one all the same, though the reset with H3_REQUEST_REJECTED is allowed. Ours goes on for `DRAIN` (5 s) after its GOAWAY, resets such a request and sleeps. | `goaway::lemma_rejected_is_owed` | 9114 §5.2 |
| MM-83 | Too strict, small: a server that keeps only the bytes of its close may not send them again, as the packet number was used. Ours takes a new number each time, so it is not touched. | `ends::lemma_same_close_refused` | 9000 §10.2.1 |
| MM-84 | Too strict: a server that closes with PROTOCOL_VIOLATION on a client that sent different bytes for one place of a stream is refused; the RFC allows that. Ours makes no such close, so it is not touched. | `drops::lemma_changed_data_close` | 9000 §2.2 |
| MM-85 | Frames from a terminal state: a response acknowledged to its end may be sent again without end, and be reset after that. `frame_ok` looks at no acknowledgement. Ours sends nothing from there (`DataRecvd`). | `closed::lemma_sent_after_all_acked`, `lemma_reset_after_all_acked` | 9000 §3.3 |
| MM-86 | Too strict: a server may not replace the client's connection IDs at once, by a NEW_CONNECTION_ID whose Retire Prior To retires the excess: those to be retired count against the limit. | `closed::lemma_replacing_id_refused` | 9000 §5.1.1 |
| MM-87 | A lost RESET_STREAM or STOP_SENDING need not be sent again. A server that resets a request for its own reason (H3_REQUEST_REJECTED, header section too large) owes nothing more once the frame has gone, lost or not, and the client waits for ever; no `Duty` is about STOP_SENDING. Ours sends both again (`on_reset_lost`, `stop_lost`). | `debt::lemma_lost_reset_forgotten`, `lemma_lost_stop_forgotten` | 9000 §13.3 |
| MM-88 | Too strict: frames of a packet declared lost are owed again though the client has acknowledged it since; a server that sends them no second time, as it SHOULD, is refused. Ours sends them again, so it is not touched. | `debt::lemma_acknowledged_is_owed` | 9000 §13.3 |
| MM-89 | Too strict: one congestion controller, NewReno, to the byte. No other may be used (9002 §7), nor may the loss of a packet sent before the client had its keys be ignored (§7.4); by reading, nor may one packet go past the window on entering recovery (§7.3.2). Ours is that NewReno. | `closed::lemma_early_loss_counts` | 9002 §7 |
| MM-90 | After an apparent migration no challenge is owed to the path the client left (`owes_challenge` is about `current_path` alone), so one who sends the client's packets on from elsewhere, ahead of them, keeps the connection. By reading, no second validation in 1200 bytes is owed either where the first challenge went in a smaller datagram (§8.2.1; ours misses one such case, carryover `dq-second-probe`). Ours challenges both paths (`migrate_to`). | `debt::lemma_left_path_unasked` | 9000 §9.3.3 |
| MM-91 | Retry, too strict and too weak: a client that comes back with an expired Retry token may not be told so with INVALID_TOKEN, as the RFC says a server SHOULD, and need not be told anything. Ours says nothing, and the client waits until it gives up. | `retry::lemma_invalid_token_refused`, `lemma_stale_token_unanswered` | 9000 §8.1.2 |
| MM-92 | Nothing says where the key of the Retry tokens comes from: with 32 zero bytes, which let anyone make a token of ours, `retry_ok` holds. `Server::boot` ensures that ours was drawn; `master` alone does not say it. | `retry::lemma_known_key_retry`, `lemma_forged_token` | 9000 §8.1.4 |
| MM-93 | Too strict, small: an address that returned our Retry's token is not `validated`, so the limit of three times the bytes received stays until its first Handshake packet. The RFC lets a server lift it. | `retry::lemma_token_validates_nothing` | 9000 §8.1 |

Read, no lemma: MM-15, a datagram that `wait` took while a timer was due is `held`, and in no `Recv` until its unit runs, so
`received_ok` cannot oblige the server to take it.

Closed by 7c538c9b, each with its `*_rejects` lemma in `critic/fixed.rs`: MM-1 (hanging up on everyone), MM-2 (clock reads left
out of a life that is over), MM-3's idle read, MM-4 (no probe after a PTO), MM-6 (a violation met by silence), MM-7 (IDs from
TLS's random bytes), MM-7b (a reset token given twice), MM-8 (a close's reason, an ACK's delay, `grow`), MM-9 (only its
RESET_STREAM has a lemma; the challenge, the retirement and the credit by reading), MM-11 (the handshake deadline), MM-12 (the
token in the transport parameters), MM-13 (persistent congestion counted twice).

Closed by 3b41c653 (live's second review found them too: R1, R2, R7, R11 to R13), same file: MM-5 (SETTINGS never sent), MM-16
(nothing owed after a NAT rebinding), MM-17 (one challenge for two addresses), MM-18 (STREAM after RESET_STREAM), MM-19 (a retired
ID sent to), MM-21 (PATH_RESPONSE to any address), MM-22 (a challenge in a small datagram).

Closed by 3c4034ed (live's third review, `docs/master-theorem.md`), each with a `*_rejects` lemma in the file that had the finding: MM-3
(`acts`), MM-14 (`acts`), MM-20 and MM-23 (`account`), MM-24 to MM-28 (`timers`), MM-29 and MM-30 (`goaway`), MM-31 to MM-34 (`drops`),
MM-35 and MM-36 (`paths`), MM-37 to MM-40 (`acks`), MM-41 and MM-42 (`rtt`); MM-17's rest by reading.

Closed by b1bfdcdc and a2735a52 (live), each with a `*_rejects` lemma in the file that had the finding: MM-43, MM-44 and MM-46 (`rtt`),
MM-45, MM-47 and MM-51 (`drops`), MM-48 (`acts`), MM-50 (`timers`), MM-52 to MM-59 (`outgoing`), MM-60's move (`stuck`), MM-61
(`idlimit`). The good runs now show that their first datagram holds one packet (`get::opens::lemma_first_whole`).

Closed by 23985400: MM-49 (a 1-RTT packet kept until the handshake completes, `held_back`; `acts::lemma_kept_packet_lost_rejects`, and
`lemma_kept_too_long_rejects` for the limit).

Closed by dc457a06 (live): MM-65 (a refused first packet gives the address; `acts::lemma_refused_birth_close_rejects`), MM-66 (what
was not known when the turn began excuses nothing; `busy::lemma_excused_later_rejects`), MM-67 (both KEY_UPDATE_ERROR grounds are in
`may_close`; `drops::lemma_old_keys_close_rejects`).
Closed by b6a5faba (live): MM-64 (a server never idle owes no answer; `busy::lemma_never_answered_rejects`), but see MM-74.

Rows marked proved, by reading (2026-12-22): T1 has no gap I found (the wait comes before the clock read, and all of a turn has
its read's time). F is as MM-10 says. G leaves out the work of `wait`, `observe`, `wipe579` and `boot`, which take no meter.

Read against the statement with no finding but those above: RFC 9000; RFC 9001 §4 to §9; RFC 9002 §5 to
§7; RFC 9114 §4 to §7; RFC 9204; RFC 9110 as far as `reply_to` goes; and `tls::server::spec_on_crypto` (ClientHello, negotiation, retry,
transcript, key schedule, Finished) against RFC 8446 §4, §7 and §9. That TLS function takes secp256r1 and TLS_AES_128_GCM_SHA256 alone, and picks
no certificate by server name; the RFC allows each.

Compared with the RFC texts by a script or by eye, all equal: `spec_huff_code` (257 codes, from the bit column of RFC 7541 Appendix B),
`spec_static_entry` (the 99 entries of RFC 9204 Appendix A), the initial salt, the HelloRetryRequest random, the labels, the numbers of
frames, streams, settings, transport parameters and HTTP/3 errors.

## Witnesses (`crates/shell/src/critic/runs.rs`)

| Run | Verdict | Lemma |
|-----|---------|-------|
| Boot, clock, pool, a 1200-byte datagram of an unknown version, its Version Negotiation answer; every byte given | accepted | `lemma_good_vn` |
| The server sends before it received anything | rejected | `lemma_unprompted_send_rejects` |
| That answer with any other byte, or to any other address | rejected | `lemma_wrong_vn_rejects` |
| A second answer to that datagram | rejected | `lemma_vn_twice_rejects` |
| That datagram left without its answer | rejected | `lemma_vn_unanswered_rejects` |
| Two starts in one history | rejected | `lemma_second_start_rejects` |

The rejections are instances of `lemma_sent_before_a_client`: until a datagram that can open a connection comes, nothing
but such an answer is sent. After one has come, no rejection is proved yet, and MC-26 stands: a connection's run is witnessed
against `master` only.

Against `master::accounts` (`critic/master_runs.rs`), whatever account is offered:

| Run | Verdict | Lemma |
|-----|---------|-------|
| The Version Negotiation run above | accepted, with no connection | `lemma_master_good_vn` |
| Boot, clock, pool, the client Initial of RFC 9001 Appendix A.2 (its packet, keys and size; any 241 bytes of CRYPTO data) | accepted, with the connection it begins | `hello::lemma_good_first_packet` |
| That run with CRYPTO data that begins no ClientHello, and the server's answer: one Initial with the alert 0x10a in a CONNECTION_CLOSE, its IDs and reset token drawn from the pool | accepted | `alert::lemma_good_alert` |
| That run, then the closing period of 3,072,000 µs (three probe timeouts, no round trip measured yet) slept through and the state dropped: a connection from birth to end | accepted | `goodbye::lemma_good_end` |
| A whole connection (`critic/get/`): Appendix A.2's Initial, the server's flight in 1200 bytes, the client's Finished, HANDSHAKE_DONE with the SETTINGS, the client's control stream, one GET and its ACK of HANDSHAKE_DONE, which is counted (`Acked`), its response, a sleep of up to 1 ms, the client's close with H3_NO_ERROR; 16 events, 16 acts, every datagram the protection of its packets | accepted | `get::built::lemma_good_get_wire`, `get::built::lemma_good_get_page` |
| A datagram sent before any of 1200 bytes came, and no Version Negotiation answer | rejected | `lemma_master_unprompted_send_rejects` |
| A clock that runs back | rejected | `lemma_master_clock_back_rejects` |
| A datagram whose time is not its turn's | rejected | `lemma_master_free_time_rejects` |

What the whole connection still assumes, each a named premise in `critic/get/run.rs`: `tls_good` and `events_good` (`spec_on_crypto` takes
the ClientHello and the Finished, and puts out the keys: no proof can run X25519 and SHA-256 over a trace), `http_good` (the
request is one `reply_to` answers with those bytes) and room within both sides' limits. `http_good` holds of ten real bytes, `GET
https://a/`, and the 200 with the page, for a certificate that names `a` (`get::built::lemma_good_get_page`). It sleeps once, on
an open connection, for at most 1 ms (`get::asleep::lemma_asleep`: every clause of `asleep_ok` can be met at once); and at that point it
may sleep up to the very time of its probe timeout or idle timeout, whichever is first (`lemma_asleep_until`). If the client stays silent
past that time, the server may count the probe timeout (`get::probe::lemma_good_pto`); the probe itself, `Lost` and `Persist` have no
accepting run.

After a client has connected, one bad step per rule (`critic/master_rejects.rs`), rejected whatever the connection's account
was: a replayed packet, a packet number used twice, more than three times the bytes of an unvalidated address, bytes that are
not the packets' protection, an ACK of a packet never opened, a response to no request, other bytes than the stream holds, data
past the client's limit, HANDSHAKE_DONE too early, CRYPTO bytes TLS did not write, anything but a close after the end, a close
with no ground, and a server that sleeps on an unanswered request or past a deadline.

## Plan

1. Findings on what exists; report each to cl-live. 2. Read the connection relations against the RFCs (TLS, QUIC, HTTP).
3. What boot, `crates/os` and `main` add. 4. The witnesses: a full good run (handshake, GET, response, close) and a bad
run per clause. 5. Check each fix and the new `master.rs` the same way, clause by clause.

## Where it stopped (2026-12-23)

Not begun or not finished:

- An accepting run for the probe itself. A start: `Run` gets a field `probe: Option<Seq<u8>>`, event 15 is then a `Sent` with a PING packet in
  place of the client's close, and `within` allows 15 acts. The change alone broke nine proofs of `critic/get` (five by rlimit), so it is not here.
  `Lost` and `Persist` have no accepting run either.
- Lemmas for what is marked "by reading" above, MC-26's accepting witness, and the rest of MM-62.
- A second reader of `master` who has not seen this list was stopped before it reported.
- MM-60 to MM-93 as listed above wait for the statement; where ours does not meet it (MM-63, MM-73, MM-76, MM-82) one of the two must change.
