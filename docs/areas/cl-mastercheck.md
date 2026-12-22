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
| MC-1 | A server that never answers. A drop now needs a pool the turn drew (e8812ebe), but a refusal needs no reason (MC-4), so every client Initial without a valid token of ours may be refused unless a Retry is owed, and no unit is ever obliged to run (no timer, pump or transmit): after any history the server may stop for good. | `silent::lemma_silent_deaf`, `lemma_stop_dead`, `lemma_silent_turn` | 9000 §13.2.1, 9114 §4.1 | open |
| MC-2 | The first view was free: with invented reset tokens not even Version Negotiation was owed. | `runs::lemma_vn_unanswered_rejects` | 9000 §6.1 | fixed, e8812ebe |
| MC-3 | A datagram's and a unit's time was unrelated to the clock. | `random::lemma_off_time_rejects`, `lemma_free_time_rejects` | 9000 §10.1 | fixed, e8812ebe |
| MC-4 | Every client's first Initial may be refused, without load and without reason (1c13ba54: from 8 handshakes on a Retry is owed instead): `accepted_ok(.., None, ..)` holds of every datagram, so `allowed_refuse_err` beside it says nothing. | `frames::lemma_every_initial_refused` | 9000 §5.2.2 | open |
| MC-5 | A timer or pump unit could give its connection any peer addresses. | `frames::lemma_readdress_rejects` | 9000 §8, §9 | fixed, e8812ebe |
| MC-6 | A clock could run back and the backlog vanish: fixed, e8812ebe. Left: a unit may set its own slot's timer and memory, and `size`, to anything. | `random::lemma_off_time_rejects`; `frames::lemma_timer_unwinds` | - | partly open |
| MC-7 | The cost bound is a constant of about 1.4e17 ticks (over 4 years at 1 ns); its `d` and `log n` terms are under 1/500 of it, so a turn quadratic in its bytes fits. And `n` is the number of slots (`view_ok`: `size == slots.len()`), not what the connections hold. | `cost::*` | - | open |
| MC-12 | A slot's pump may forget every request of an open connection (`qs_retire_step` never asks that the connection is closed): a request arrives whole and is never answered. | `conns::lemma_requests_forgotten` | 9114 §4.1 | open |
| MC-13 | The same step may replace a held request by any other: the server answers what no client asked. | `conns::lemma_request_forged` | 9114 §4.1 | open |
| MC-14 | A stateless reset may leave the connection open, with any TLS state and keys. | `conns::lemma_reset_swaps_keys` | 9000 §10.3.1 | open |
| MC-15 | A transmit unit may send nothing whatever is owed: `polled_out` is not in `unit_step`. | `conns::lemma_transmit_sends_nothing` | 9000 §13.2.1 | open |
| MC-16 | A datagram may leave any TLS state and any Initial and Handshake keys. | `keys::lemma_receive_any_tls` | 9001 §5, 8446 §4 | open |
| MC-17 | It may install any 1-RTT keys, made of no handshake, when none were held before `settle`. | `keys::lemma_receive_any_one_rtt_keys` | 9001 §5.1 | open |
| MC-18 | `poll_transmit` with nothing to send may close the connection and tell nobody (`lc` is in no frame). | quic `conn_vocab::critic::lemma_poll_closes_silently` | 9000 §10 | open |
| MC-19 | A datagram may set the next 1-RTT packet number to one already used, so a nonce is reused (`spaces` is in no frame). | `..::lemma_datagram_rewinds_numbers` | 9000 §12.3, 9001 §5.3 | open |
| MC-20 | A datagram with one authentic packet may close an open connection, with any code. | `..::lemma_datagram_closes` | 9000 §10.2 | open |
| MC-9 | The randomness drawn meant nothing. Now a datagram is taken only just after a pool is drawn, and its unit runs on that pool (`unit_tied`). | `random::lemma_off_time_rejects` | 9000 §5.1, §10.3, 8446 C.1 | fixed, e8812ebe |
| MC-10 | Any response answers the next request, whatever it asked, unless its authority is not the certificate's (1c13ba54: 421): neither the handler nor the rest of the request is named. | `http::lemma_any_response_answers` | 9110 §9.3.1 | open |
| MC-27 | A body call that is not `Busy` may close h3 and forget every held request, other streams' too. | `http::lemma_body_forgets_requests` | 9114 §4.1 | open |
| MC-28 | h3's pump may empty the queue of responses not yet written, or put other bytes in it. | `http::lemma_pump_swaps_queue` | 9114 §4.1 | open |
| MC-29 | The bytes of any STREAM frame sent may be any others of the same length, first sent or sent again: no response need reach its client. | quic `conn_vocab::critic::lemma_poll_sends_other_bytes` | 9000 §2.2, 9114 §4.1 | open |

MC-12 to MC-15 are steps of `unit_ok`; MC-16 to MC-20, MC-28 and MC-29 are steps of the relations it is made of, taken alone:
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

## Findings against `master::master` (statement at 92c96575; `turn` ensures its clauses T1, F and G)

It checks each act against the history's bytes, so by reading it closes MC-1 to MC-6 and MC-10. The witnesses below
prove that for the clocks (MC-3, MC-6); for the others no `*_rejects` lemma says so yet. Lemmas in `critic/account.rs`:

| id | What the statement allows | Lemma | RFC | State |
|----|---------------------------|-------|-----|-------|
| MM-1 | Hanging up on everyone: H3_NO_ERROR is always a reason, and APPLICATION_ERROR stands for it in Initial packets. | `lemma_hang_up` | 9000 §10.2, 9114 §5.2 | open |
| MM-2 | A life that is over may leave out its clock reads, and then nothing is owed at any of them, nor any datagram taken up. `grows` would forbid it and is not in `master`. | `lemma_deaf_life` | 9000 §13.2.1 | open |
| MM-3 | `moves` counts any act: reading nothing from an unused stream is one, for ever. | `lemma_idle_act` | - | open |
| MM-4 | A probe timeout obliges no probe: after `Act::Pto` nothing sent and not lost is owed. | `lemma_probe_not_owed` | 9002 §6.2.4 | open |
| MM-5 | SETTINGS is never owed while the witness has no stream 3. | `lemma_settings_not_owed` | 9114 §6.2.1 | open |
| MM-6 | A violation may be met by silence: no CONNECTION_CLOSE is owed, nor an `Act::Refused` for a packet that opens to an error. | `lemma_silent_violation`, `lemma_error_ignored` | 9000 §11.1 | open |
| MM-7 | A connection ID may be bytes of the pool TLS draws its secrets from. | `lemma_secret_on_the_wire` | 8446 C.1, 9000 §5.1 | open |
| MM-7b | A draw is never used up: two connections may have the same ID and reset token. | `lemma_draw_reused` | 9000 §5.1, §10.3 | open |
| MM-8 | Free fields: a close's reason, an ACK's delay, `Acked`'s `grow`. | `lemma_any_reason`, `lemma_any_ack_delay`, `lemma_window_grows_unused` | 9000 §13.2.5, 9002 §7.8 | open |
| MM-10 | The measurements `r` are anyone's: zeros meet F and G. | `lemma_free_measurements` | - | open |
| MM-11 | Too strict: the server drops an unfinished handshake at 10 s (`hs_timeout_step`); `gone_ok` forbids it. | `lemma_handshake_deadline_forbidden` | 9000 §10 | open |
| MM-12 | The stateless reset token in our transport parameters may be anything, the same for every client. | `lemma_any_reset_token` | 9000 §10.3 | open |
| MM-13 | Persistent congestion may be declared again and again for the same lost packets: each time the window falls to the minimum, and each counts for `moves`. | `acts::lemma_persist_again` | 9002 §7.6.2 | open |
| MM-14 | A packet may be opened before it came: nothing ties `Opened`'s datagram to the turn its act stands in, so the round trip its ACK measures, and the timeouts from it, may be shorter than any real one. | `acts::lemma_opened_early` | 9002 §5.1 | open |

Rows marked proved, and the acts (2026-12-22), by reading: T1 has no gap I found (the wait comes before the clock read, and
all of a turn has its read's time). F is about the server only through `turn`'s `res()`, else MM-10. G leaves out the work of
`wait`, `observe`, `wipe579` and `boot`, which take no meter. Acts: `Tls`, `Acked`, `Lost`, `Pto`, `Sent` and `Gone` are each
limited (by bytes, by packet, by time); `Read` (MM-3), `Persist` (MM-13) and `Refused` may be repeated without end, the last
with no effect I found, since the connection is then ending.

Read, not a lemma: MM-15, a datagram that `wait` took while a timer was due is `held`, and in no `Recv` until its unit runs, so
`received_ok` cannot oblige the server to take it. MM-9, not owed: aborting a malformed request, RESET_STREAM after STOP_SENDING, RETIRE_CONNECTION_ID, a PATH_CHALLENGE
after a migration, new credit.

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
but such an answer is sent. After one has come, no rejection is proved yet. The handshake, GET, response and close run is
still to do; it needs MC-26's witness first.

Against `master::accounts` (`critic/master_runs.rs`), whatever account is offered:

| Run | Verdict | Lemma |
|-----|---------|-------|
| The Version Negotiation run above | accepted, with no connection | `lemma_master_good_vn` |
| Boot, clock, pool, the client Initial of RFC 9001 Appendix A.2 (its packet, keys and size; any 241 bytes of CRYPTO data) | accepted, with the connection it begins | `hello::lemma_good_first_packet` |
| A datagram sent before any of 1200 bytes came, and no Version Negotiation answer | rejected | `lemma_master_unprompted_send_rejects` |
| A clock that runs back | rejected | `lemma_master_clock_back_rejects` |
| A datagram whose time is not its turn's | rejected | `lemma_master_free_time_rejects` |

After a client has connected, one bad step per rule (`critic/master_rejects.rs`), rejected whatever the connection's account
was: a replayed packet, a packet number used twice, more than three times the bytes of an unvalidated address, bytes that are
not the packets' protection, an ACK of a packet never opened, a response to no request, other bytes than the stream holds, data
past the client's limit, HANDSHAKE_DONE too early, CRYPTO bytes TLS did not write, anything but a close after the end, a close
with no ground, and a server that sleeps on an unanswered request or past a deadline.

## Plan

1. Findings on what exists; report each to cl-live. 2. Read the connection relations against the RFCs (TLS, QUIC, HTTP).
3. What boot, `crates/os` and `main` add. 4. The witnesses: a full good run (handshake, GET, response, close) and a bad
run per clause. 5. Check each fix and the new `master.rs` the same way, clause by clause.
