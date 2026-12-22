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

## Findings against `master::master` (statement at 2bc0a9be; `turn` ensures its clauses T1, F and G)

Open, each with a lemma `critic::lemma_open_findings` calls (`critic/account.rs`, `acts.rs`, `rtt.rs`, `timers.rs`, `drops.rs`, `outgoing.rs`, `stuck.rs`, `idlimit.rs`):

| id | What the statement allows | Lemma | RFC |
|----|---------------------------|-------|-----|
| MM-10 | The measurements `r` are anyone's: zeros meet F and G. About the server only through `turn`'s `res()`. | `lemma_free_measurements` | - |
| MM-43 | Too strict: the late acknowledgment of a packet declared lost must be sampled. Ours and A.7 keep no record of it. | `rtt::lemma_lost_packet_sampled` | 9002 §5.1, A.7 |
| MM-44 | Too strict: only the first ACK frame of a packet gives a sample; ours takes each. | `rtt::lemma_second_ack_unsampled` | 9002 §5.1 |
| MM-45 | Too strict: old read keys are owed until three PTOs after the client's first packet under the new ones ("no more than" in the RFC); ours counts from its own update. | `drops::lemma_old_keys_kept_longer` | 9001 §6.5 |
| MM-46 | Too strict: a window not full may not grow, also when the burst limit held the server back; the RFC excepts pacing, and ours does (`under_used`, phase-cl-stage). | `rtt::lemma_paced_window_stays` | 9002 §7.8 |
| MM-47 | The datagram that begins a connection owes only its first packet: others coalesced in it are passed over, their violations too (`received_ok` asks nothing where `until_tick` is None). | `drops::lemma_first_datagram_rest` | 9000 §12.2 |
| MM-48 | Too strict: a life begun by a refused packet has no `Opened`, so `longest_ptos` is 0: its closing period is due as it begins (`due_at`), while `gone_ok` keeps the state three PTOs. The server may neither sleep nor drop it. | `acts::lemma_refused_birth_wakes` | 9000 §10.2 |
| MM-50 | Too strict: only a packet of the client's opens a new burst allowance, however long the server waited: no sender that paces fits, nor ours, which opens one when its loss detection timer was due (`rs_timeout_b`). | `timers::lemma_burst_never_over` | 9002 §7.7 |
| MM-51 | A datagram whose first packet names one connection may begin another with a later packet of another ID, and both count its bytes: six times may go to an address not validated (new in 2bc0a9be: before, a connection began at offset 0). | `drops::lemma_counted_twice` | 9000 §8.1, §12.2 |
| MM-52 | A packet may follow a 1-RTT packet in one datagram: the client takes it for the end of the 1-RTT packet and opens neither, while the account has both sent, so what they carried is never owed. | `outgoing::lemma_after_short` | 9000 §12.2 |
| MM-53 | The size of a packet number is free: too few bytes and the client reads another number and opens nothing. | `outgoing::lemma_short_number` | 9000 §17.1 |
| MM-54 | An ACK may report any ECN counts; the history has no marks. | `outgoing::lemma_ecn_invented` | 9000 §13.4.1 |
| MM-55 | MAX_STREAM_DATA for a stream the client has not opened: it must close. | `outgoing::lemma_credit_unopened` | 9000 §19.10 |
| MM-56 | A second RESET_STREAM may give another error code. | `outgoing::lemma_reset_changes` | 9000 §13.3 |
| MM-57 | STREAM_DATA_BLOCKED for our control stream where the client allows us none: it must close. | `outgoing::lemma_blocked_past_limit` | 9000 §4.6 |
| MM-58 | A packet may retire the very ID it is sent to. | `outgoing::lemma_retires_its_own` | 9000 §19.16 |
| MM-59 | A datagram that elicits nothing (padded ACKs) uses none of what a PTO allows past the window and the burst limit, so any number may go while an acknowledgement is owed. | `outgoing::lemma_probes_unspent` | 9002 §6.2.4, §7 |
| MM-60 | No move left: a client that moves to a new address with another of our IDs, and has given us no unused ID of its own, can be sent nothing (the statement agrees), but the server may not wait either, nor drop, nor close. The RFC has it wait in silence, which ours does (`assign_dcid`). Any client can bring it about. A mere probe from a second address does too: its answer is owed and may not go. | `stuck::lemma_no_wait_probed`, `lemma_no_answer`, `lemma_no_packet`, `lemma_no_ack_elsewhere`, `lemma_no_wait`, `lemma_no_drop`, `lemma_no_close` | 9000 §9.3 |
| MM-61 | Too strict: `their_seqs` counts an ID of the client's as active until the client itself has us retire it, so the ID it gives in place of one we retired of our own accord is past the limit and must end the connection. | `idlimit::lemma_replacement_punished` | 9000 §5.1.1 |
| MM-62 | Verus knows nothing of what a literal `b"GET"` holds, so nothing proved said that a request h3 decodes is one the handler serves. Fixed for the handler (`handler::lemma_methods`, by arrays of characters). Open for `H3_ALPN` (quic/conn) and the `LABEL_*` of quictls/keys.rs: readable, but no proof can compare them with RFC 9001 A.1's bytes. | `handler::lemma_methods` | - |
| MM-63 | Ours does not meet it: it keeps four PATH_RESPONSEs for an address (`MAX_RESPONSES`) and drops the fifth challenge of a turn, while the statement, as the RFC, has every one answered. quiche keeps a few too. | `stuck::lemma_no_wait_probed` | 9000 §8.2.2 |
| MM-64 | A server that never waits need not answer: `asleep_ok` binds only a wait, and `moves` is content with any act, so with opening the client's next PING. A whole request may be ignored for ever; so may a due ACK, probe, close or idle end. | `busy::lemma_never_answered` | 9114 §4.1 |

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

Closed by 23985400: MM-49 (a 1-RTT packet kept until the handshake completes, `held_back`; `acts::lemma_kept_packet_lost_rejects`, and
`lemma_kept_too_long_rejects` for the limit).

Rows marked proved, by reading (2026-12-22): T1 has no gap I found (the wait comes before the clock read, and all of a turn has
its read's time). F is as MM-10 says. G leaves out the work of `wait`, `observe`, `wipe579` and `boot`, which take no meter.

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
| A whole connection (`critic/get/`): Appendix A.2's Initial, the server's flight in 1200 bytes, the client's Finished, HANDSHAKE_DONE with the SETTINGS, one GET, its response, a sleep of up to 1 ms, the client's close with H3_NO_ERROR; 16 events, 13 acts, every datagram the protection of its packets | accepted | `get::built::lemma_good_get_wire`, `get::built::lemma_good_get_page` |
| A datagram sent before any of 1200 bytes came, and no Version Negotiation answer | rejected | `lemma_master_unprompted_send_rejects` |
| A clock that runs back | rejected | `lemma_master_clock_back_rejects` |
| A datagram whose time is not its turn's | rejected | `lemma_master_free_time_rejects` |

What the whole connection still assumes, each a named premise in `critic/get/run.rs`: `tls_good` and `events_good` (`spec_on_crypto` takes
the ClientHello and the Finished, and puts out the keys: no proof can run X25519 and SHA-256 over a trace), `http_good` (the
request is one `reply_to` answers with those bytes) and room within both sides' limits. `http_good` holds of ten real bytes, `GET
https://a/`, and the 200 with the page, for a certificate that names `a` (`get::built::lemma_good_get_page`). It sleeps once, on
an open connection, for at most 1 ms (`get::asleep::lemma_asleep`: every clause of `asleep_ok` can be met at once); a sleep to
the real probe timeout is not shown. The client sends no ACK that the server counts (`Acked`).

After a client has connected, one bad step per rule (`critic/master_rejects.rs`), rejected whatever the connection's account
was: a replayed packet, a packet number used twice, more than three times the bytes of an unvalidated address, bytes that are
not the packets' protection, an ACK of a packet never opened, a response to no request, other bytes than the stream holds, data
past the client's limit, HANDSHAKE_DONE too early, CRYPTO bytes TLS did not write, anything but a close after the end, a close
with no ground, and a server that sleeps on an unanswered request or past a deadline.

## Plan

1. Findings on what exists; report each to cl-live. 2. Read the connection relations against the RFCs (TLS, QUIC, HTTP).
3. What boot, `crates/os` and `main` add. 4. The witnesses: a full good run (handshake, GET, response, close) and a bad
run per clause. 5. Check each fix and the new `master.rs` the same way, clause by clause.
