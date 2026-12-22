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
| MC-12 | A slot's pump may forget every request of an open connection (`qs_retire_step` never asked that the connection is closed). | `conns::lemma_retire_h3_rejects` | 9114 §4.1 | closed by phase-cl-httpgapsh: the retire keeps h3 and the requests held |
| MC-13 | The same step may replace a held request by any other. | `conns::lemma_retire_h3_rejects` | 9114 §4.1 | closed, as MC-12 |
| MC-14 | A stateless reset may leave the connection open, with any TLS state and keys. | `conns::lemma_reset_swaps_keys` | 9000 §10.3.1 | open |
| MC-15 | A transmit unit may send nothing whatever is owed: `polled_out` is not in `unit_step`. | `conns::lemma_transmit_sends_nothing` | 9000 §13.2.1 | open |
| MC-16 | A datagram may leave any TLS state and any Initial and Handshake keys. | `keys::lemma_receive_any_tls` | 9001 §5, 8446 §4 | open |
| MC-17 | It may install any 1-RTT keys, made of no handshake, when none were held before `settle`. | `keys::lemma_receive_any_one_rtt_keys` | 9001 §5.1 | open |
| MC-18 | `poll_transmit` with nothing to send may close an open connection and tell nobody (`lc` is in no frame). | quic `conn_vocab::critic::lemma_poll_closes_silently` | 9000 §10 | open |
| MC-19 | A datagram may set the next 1-RTT packet number to one already used, so a nonce is reused (`spaces` is in no frame). | `..::lemma_datagram_rewinds_numbers` | 9000 §12.3, 9001 §5.3 | open |
| MC-20 | A datagram with one authentic packet may close an open connection, with any code. | `..::lemma_datagram_closes` | 9000 §10.2 | open |
| MC-9 | The randomness drawn meant nothing. Now a datagram is taken only just after a pool is drawn, and its unit runs on that pool (`unit_tied`). | `random::lemma_off_time_rejects` | 9000 §5.1, §10.3, 8446 C.1 | fixed, e8812ebe |
| MC-10 | Any response answers the next request, whatever it asked. | `http::lemma_any_response_rejects` | 9110 §9.3.1 | closed by phase-cl-httpgapsh: over the run, what a request stream was sent is nothing or the whole response its bytes are owed (`answers_ok`) |
| MC-27 | A body call that is not `Busy` may close h3 and forget every held request, other streams' too. | `http::lemma_body_forgets_requests` | 9114 §4.1 | open |
| MC-28 | h3's pump may empty the queue of responses not yet written, or put other bytes in it. | `http::lemma_pump_swaps_queue` | 9114 §4.1 | open |
| MC-29 | The bytes of any STREAM frame sent may be any others of the same length, first sent or sent again: no response need reach its client. | quic `conn_vocab::critic::lemma_poll_sends_other_bytes` | 9000 §2.2, 9114 §4.1 | open |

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

## Findings against `master::master` (statement at 3b41c653; `turn` ensures its clauses T1, F and G)

Open, each with a lemma `critic::lemma_open_findings` calls (`critic/account.rs`, `critic/acks.rs`, `critic/acts.rs`, `critic/rtt.rs`, `critic/timers.rs`, `critic/goaway.rs`, `critic/drops.rs`,
`critic/paths.rs`):

| id | What the statement allows | Lemma | RFC |
|----|---------------------------|-------|-----|
| MM-3 | Rest: `Refused` uses nothing up, so a server that must close, and neither closes nor sleeps, does something for `moves` for ever. | `acts::lemma_refused_again` | 9000 §11.1 |
| MM-10 | The measurements `r` are anyone's: zeros meet F and G. About the server only through `turn`'s `res()`. | `lemma_free_measurements` | - |
| MM-14 | A packet may be opened before it came: nothing ties `Opened`'s datagram to its act's turn, so a round trip may be measured shorter than any real one. | `acts::lemma_opened_early` | 9002 §5.1 |
| MM-20 | The first NEW_CONNECTION_ID may bear any sequence number, 0 too; they need not go up by 1. | `lemma_any_sequence_number` | 9000 §5.1.1 |
| MM-23 | Too strict: a connection whose first packet is refused cannot send its close to a client with a connection ID. | `lemma_refused_birth_mute` | 9000 §7.2, §12.4 |
| MM-24 | The 1-RTT probe timeout may expire before the handshake is confirmed (`due_at` has the guard, `act_ok` has not), and nor does `act_ok` ask that the amplification limit leaves something to send. | `timers::lemma_pto_unconfirmed` | 9002 §6.2.1, §6.2.2.1 |
| MM-25 | A PTO counts, and wakes the server, while a packet waits for its loss time; then no PTO timer may be set, in any space. | `timers::lemma_pto_beside_loss` | 9002 §6.2.1 |
| MM-26 | Too strict: the backoff stays when keys are discarded. Our server resets it (`rec_step_discard`), so its next probe is refused. | `timers::lemma_backoff_outlives_keys` | 9002 §6.2.2, A.11 |
| MM-27 | Too strict: after a move, the PTO of a packet sent to the old address is by the old path's round trip; ours uses the active path's (`LdEnv::active`), so it wakes too late for the statement. | `timers::lemma_pto_of_old_path` | 9002 A.8, 9000 §9.4 |
| MM-28 | A burst has no limit but the window's: `burst` only excuses a sleep (`may_go`). | `timers::lemma_burst_unlimited` | 9002 §7.7 |
| MM-29 | The control stream may hold a GOAWAY with any number, for no reason: 0 refuses every request, 1 is an ID no client may accept. Our shell never calls `shutdown`, so stream 3 is `ctrl_preamble()`. | `goaway::lemma_any_goaway` | 9114 §5.2, §7.2.6 |
| MM-30 | True and useless: after GOAWAY 0 every request may be reset as H3_REQUEST_REJECTED, and none is owed an answer, on every connection. | `goaway::lemma_goaway_serves_none` | 9114 §5.2 |
| MM-31 | A later Initial packet in a datagram under 1200 bytes may be opened, and must be: ours drops it (`gate_spec`), as the RFC has it, and so breaks `received_ok`. | `drops::lemma_small_initial_owed` | 9000 §14.1 |
| MM-32 | The same of a later Initial with another Source Connection ID. | `drops::lemma_other_scid_owed` | 9000 §7.2 |
| MM-33 | Too strict: two closes the RFC lets a server make, and ours makes, have no ground: more IDs in need of retirement than the limit, and a client that retires the ID its packet came to. | `drops::lemma_no_retirement_limit`, `drops::lemma_no_retired_own_id` | 9000 §5.1.2, §19.16 |
| MM-34 | The integrity limit is on the length of the whole history: past it every connection may be closed; a connection past its own count need not be. | `drops::lemma_integrity_by_history` | 9001 §6.6 |
| MM-35 | A path's validation resets neither the window nor the round trip, a MUST; ours resets both (`rec_step_validated`) and so is held to the old ones. | `paths::lemma_validation_resets_nothing` | 9000 §9.4 |
| MM-36 | Too strict: a lost packet of PATH_CHALLENGE and PATH_RESPONSE alone halves the window; ours takes it for no congestion signal (`path_datagram`). | `paths::lemma_probe_loss_counts` | 9000 §9.4 |
| MM-37 | Datagrams that elicit no acknowledgment have no limit and need no cause: ACKs sent again and again, to nothing received. | `acks::lemma_ack_unasked` | 9000 §13.2.1 |
| MM-38 | A padded packet that elicits nothing is in flight, and goes past the window: the clause looks at `eliciting`, not `counts`. | `acks::lemma_padding_past_window` | 9002 §2, §7 |
| MM-39 | Too strict: every packet number ever received must be remembered, in bounded memory: a late packet below 32 remembered ranges is owed. Ours drops it (`is_duplicate_spec`), as §12.3 has it. | `acks::lemma_every_number_kept` | 9000 §12.3, §13.2.3 |
| MM-40 | Too strict: the closing period and the idle timeout are exact, by the current path's PTO; the RFC has "at least", and ours waits by the longest over its paths (`pto_spec`). | `acks::lemma_waits_at_least`, `acks::lemma_due_wakes` | 9000 §10.1, §10.2 |
| MM-41 | Too strict: persistent congestion leaves `min_rtt` as it was; the RFC has it set to the newest sample, and ours does (`pc_apply`). | `rtt::lemma_min_rtt_stays` | 9002 §5.2 |
| MM-42 | Too strict: losses found too close together for persistent congestion are judged again by every later estimate, and a shorter round trip then owes a collapsed window. Ours judges a batch once. | `rtt::lemma_old_losses_judged_again` | 9002 §7.6.2 |
| MM-43 | Too strict: the late acknowledgment of a packet declared lost must be sampled. Ours and A.7 keep no record of it. | `rtt::lemma_lost_packet_sampled` | 9002 §5.1, A.7 |
| MM-44 | Too strict: only the first ACK frame of a packet gives a sample; ours takes each. | `rtt::lemma_second_ack_unsampled` | 9002 §5.1 |
| MM-45 | Too strict: old read keys are owed until three PTOs after the client's first packet under the new ones ("no more than" in the RFC); ours counts from its own update. | `drops::lemma_old_keys_kept_longer` | 9001 §6.5 |
| MM-46 | Too strict: a window not full may not grow, also when the burst limit held the server back; the RFC excepts pacing, and ours does (`under_used`, phase-cl-stage). | `rtt::lemma_paced_window_stays` | 9002 §7.8 |
| MM-47 | The datagram that begins a connection owes only its first packet: others coalesced in it are passed over, their violations too (`received_ok` asks nothing where `until_tick` is None). | `drops::lemma_first_datagram_rest` | 9000 §12.2 |

Read, no lemma: MM-15, a datagram that `wait` took while a timer was due is `held`, and in no `Recv` until its unit runs, so
`received_ok` cannot oblige the server to take it. MM-17, what is left: one draw may be every challenge to one address, so an
answer that came late to an old one validates the new (9000 §8.2.1, "unpredictable data in every PATH_CHALLENGE frame").

Closed by 7c538c9b, each with its `*_rejects` lemma in `critic/fixed.rs`: MM-1 (hanging up on everyone), MM-2 (clock reads left
out of a life that is over), MM-3's idle read, MM-4 (no probe after a PTO), MM-6 (a violation met by silence), MM-7 (IDs from
TLS's random bytes), MM-7b (a reset token given twice), MM-8 (a close's reason, an ACK's delay, `grow`), MM-9 (only its
RESET_STREAM has a lemma; the challenge, the retirement and the credit by reading), MM-11 (the handshake deadline), MM-12 (the
token in the transport parameters), MM-13 (persistent congestion counted twice).

Closed by 3b41c653 (live's second review found them too: R1, R2, R7, R11 to R13), same file: MM-5 (SETTINGS never sent), MM-16
(nothing owed after a NAT rebinding), MM-17 (one challenge for two addresses), MM-18 (STREAM after RESET_STREAM), MM-19 (a retired
ID sent to), MM-21 (PATH_RESPONSE to any address), MM-22 (a challenge in a small datagram).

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
but such an answer is sent. After one has come, no rejection is proved yet. The handshake, GET, response and close run is
still to do; it needs MC-26's witness first.

Against `master::accounts` (`critic/master_runs.rs`), whatever account is offered:

| Run | Verdict | Lemma |
|-----|---------|-------|
| The Version Negotiation run above | accepted, with no connection | `lemma_master_good_vn` |
| Boot, clock, pool, the client Initial of RFC 9001 Appendix A.2 (its packet, keys and size; any 241 bytes of CRYPTO data) | accepted, with the connection it begins | `hello::lemma_good_first_packet` |
| That run with CRYPTO data that begins no ClientHello, and the server's answer: one Initial with the alert 0x10a in a CONNECTION_CLOSE, its IDs and reset token drawn from the pool | accepted | `alert::lemma_good_alert` |
| That run, then the closing period of 3,072,000 µs (three probe timeouts, no round trip measured yet) slept through and the state dropped: a connection from birth to end | accepted | `goodbye::lemma_good_end` |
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
