# cl-witness: the statement itself

Three questions about `crates/shell/src/master.rs` (row H): can a history meet it, what refuses the breach of each clause, and which bad server
does it let through. Everything here is ghost.

## Histories it accepts

| History | Lemma |
|---|---|
| start, whole handshake, one GET answered, an ACK counted, a sleep, the client's close | `get::built::lemma_good_get_page` |
| the same, then silence: the state goes by the idle timeout, and a stray byte that comes later is owed nothing (`Run::idle`, `get/idle.rs`) | the same |
| either of the two with a key update: the client's GET is the first packet of generation 1, and the response and the client's close are of it (W2, `Run::upd`) | `get::built::lemma_good_get_updated` |
| any of these after a Retry: the client's first Initial, the Retry, and the connection that its second Initial begins, to the end (W1, `Run::asked`, `get/asked.rs`) | `get::built::lemma_good_get_retried` |
| any of these whose response is lost: the probe timeout expires, the server declares the packet lost in place of a probe (RFC 9002 §6.2.4), takes it off the window once, sends the response again under a new number, and the run ends there (W3, `Run::lost`, `get/lost.rs`) | `get::built::lemma_good_get_resent` |
| start, an Initial without a token, the Retry (`lemma_a_is_first`: RFC 9001 A.2's Initial is such a one) | `retry_run::lemma_master_good_retry` |
| the same, then the client's second Initial with the Retry's ID and token, and the connection it begins; the token is `Valid` of its first ID | `retried::lemma_good_retried` |
| start, an unknown version, Version Negotiation | `master_runs::lemma_master_good_vn` |
| an Initial that opens to an error, its close, the closing period, the end | `alert::lemma_good_alert`, `goodbye::lemma_good_end` |

Each meets all of `accounts`, the five open conjuncts too. Crypto stays spec fns. Premises left: `tls_good`, `events_good` (TLS takes the messages),
room in both sides' limits, and for the idle end `late`: both sides' idle timeouts not both zero, and the last clock read after the timeout and
three PTOs. `late` bounds the PTO for any round trip there was (`idle::lemma_rtt_low`).

Not witnessed (carryover `cl-witness`):

- **A loss that an ACK decides** (RFC 9002 §6.1: a later number acknowledged, and three numbers or a loss delay between). W3's is decided by
  the probe timeout alone, and `Lost` is accepted there by the third arm of `lost_ok`; the first arm has no accepting run. The client's ACK
  in `c_get` would leave out number 0 and a later one name number 1 a loss delay on, so it is a run of its own and not a flag.
- **An ACK of the packet sent again**, and with it the end of a stream whose bytes went twice.
- **`Persist`** (RFC 9002 §7.6), and a probe sent as a probe (W3's sends the data again in its place).

## Each clause, and the critic that refuses its breach

Files are under `crates/shell/src/critic`; every lemma is `lemma_*_rejects`. Where the file is not given it is `clauses`, whose premises are the
breach alone.

| Clause | Refused by |
|---|---|
| `accounts_proved`: `begins_with`, `one_clock` | `starts_again`; `master_runs`: `master_clock_back`, `master_free_time` |
| `life_timed`, `numbers_rise` | `fixed`: `deaf_life`; `received`: `ticks_back`; `numbers`: `number_twice` |
| `owned_once`, `draws_apart` | `owned_twice`; `fixed`: `id_twice` |
| `resets_apart`, `sents_for` | `caused`: `reset_shows_a_tls_draw`, `uncaused`, `retry_to_given`, `reset_to_living` |
| `rand_apart` (`id_made_at`) | `fixed`: `id_reused` |
| `ids_apart` | `id_shared` |
| `close_last` | `shut`: `data_after_close`, `other_close` |
| `reads_heard`, `replies_owed` | `reads`: `unheard`, `read_unheard`, `read_twice`; `owed`: `wrong_reply`, `reply_twice`, `unsaid_frame` |
| `crypto_given`, `crypto_said`, `params_told` | `spoken`: `ungiven`, `unspoken`; `sourced`: `other_params` |
| `moves` | `busy`: `never_answered`, `excused_by_others`, `excused_later`, `pings_are_no_progress`, `same_bytes_again`; `debt`: `same_id_again` |
| `retry_first`, `retry_made` | `caused`: `retry_names_another`, `retry_of_an_old_draw`, `retry_unlawful`, `retries_of_one_id`, `retry_to_a_new_ones_id` |
| `passed_over` in `received_ok` | `acks`: `acked_record_drops`, `filled_behind_drops`, `room_again_drops`, `short_record_drops` |
| `received_ok` | `caused`: `dead_unreset`, `version_untold`; `drops`: `first_datagram_rest`; `ends`: `move_ignored`; `fixed`: `error_ignored`; `reset_ignored`, `reset_ignored_by_all` |
| `life_ok`: `tokens_ok`, `goaways_ok` | `fixed`: `any_reset_token`; `goaway`: `any_goaway`, `goaway_serves_none` |
| `act_ok`: the first act; after the last | `received`: `first_elsewhere`, `first_left_out`; `born_after_the_stop`; `after_gone` |
| `settled` before the next | `unsettled` |
| `Tick` | `tick_no_clock` |
| `Opened`, `Refused` | `master_rejects`: `replay`, `taken_rest`, `keys_of_an_earlier_turn`; `acts`: `opened_early`, `kept_too_long`, `refused_again`; `received`: `other_turn`, `untimed_packet`, `other_than_the_refused`; `drops`: `small_initial_owed`, `other_scid_owed`, `counted_twice` |
| `Tls` | `received`: `skipped_crypto`; `level_over`, `tls_undrawn` |
| `Read` | `fixed`: `idle_act`; `read_ahead`, `end_invented`, `read_after_end` |
| `Reply` | `answered_twice`, `reply_unasked` |
| `Acked`, `Lost` | `ack_invented`, `loss_invented`, `loss_of_acked` |
| `Counted` | `fixed`: `unused_window`; `counted_twice`, `loss_grows` |
| `Dropped` | `forgets_address` |
| `Pto` | `timers`: `pto_unconfirmed`, `pto_beside_loss` |
| `Persist` | `fixed`: `persist_again`; `persist_invented` |
| `Reset` | `reset_invented` |
| `Gone` | `caused`: `gone_too_soon`, `gone_turns_later`; `gone_alive` |
| `sent_allowed`: its packets, their bytes, what it rests on | `no_packet`, `rests_on_later`; `master_rejects`: `wrong_bytes` |
| its size | `too_large`, `small_initial`; `fixed`: `small_challenge` |
| where it goes | `to_a_stranger`, `off_path`; `master_rejects`: `amplification` |
| window and burst | `past_window`, `loss_uncounted`; `timers`: `burst_unlimited`; `acks`: `padding_past_window`; `outgoing`: `probes_unspent` |
| what elicits nothing | `acks`: `ack_unasked`, `acks_without_end` |
| after the end | `master_rejects`: `talks_after_close`; `drains_aloud`, `after_reset`; `drops`: `closes_unlimited` |
| `fresh_ok` | `id_undrawn`; `fixed`: `challenge_twice`, `secret_on_the_wire`, `any_reset_token` |
| `packet_allowed`: number | `master_rejects`: `pn_reuse`; `outgoing`: `short_number` |
| keys | `discarded_keys`, `keys_ahead`, `keys_behind`, `past_confidentiality` |
| place in the datagram | `two_ids`; `outgoing`: `after_short` |
| connection IDs, parameters | `fixed`: `retired_cid`, `rebound_unreached`; `outgoing`: `retires_its_own`; `params_other_id`; `received`: `wrong_odcid` |
| `frame_ok`: CRYPTO, HANDSHAKE_DONE | `master_rejects`: `other_handshake`, `early_done` |
| STREAM | `master_rejects`: `unasked_response`, `other_bytes`, `past_credit`; `fixed`: `data_after_reset`; `closed`: `sent_after_all_acked`; `control_ended`, `ended_short`, `past_all_credit`, `past_streams`, `goaway_unasked` |
| ACK | `master_rejects`: `false_ack`; `fixed`: `any_ack_delay`; `outgoing`: `ecn_invented` |
| RESET_STREAM, STOP_SENDING | `outgoing`: `reset_changes`; `final_size_wrong`, `reset_groundless`, `stop_groundless`, `stop_of_control` |
| MAX_* | `outgoing`: `credit_unopened`; `credit_back`, `stream_credit_back`, `streams_back` |
| *_BLOCKED | `outgoing`: `blocked_past_limit`; `blocked_elsewhere`, `blocked_bidi` |
| NEW_CONNECTION_ID, RETIRE_CONNECTION_ID | `account`: `any_sequence_number`; `drops`: `id_issued_twice`, `id_zero_again`; `too_many_ids`, `retires_unknown` |
| PATH_CHALLENGE, PATH_RESPONSE | `challenge_again`, `response_twice`; `fixed`: `response_elsewhere` |
| `close_ok`: its ground | `master_rejects`: `groundless_close`; `fixed`: `hang_up`, `any_reason`; `drops`: `stop_without_goaway`, `integrity_by_history`; `close_misnamed` |
| in the clear; the second | `app_close_in_clear`, `close_changes` |
| `ending`, `must_close` | `fixed`: `silent_violation`; `ends`: `close_unreadable`; `drops`: `late_crypto` |
| `asleep_ok`, each duty | `sleeps_on` for any; `master_rejects`: `sleeps_on_request`, `oversleeps`; `fixed`: `no_probe`, `no_reset`, `no_settings`; `debt`: `no_spare_id`, `uni_credit_never`, `one_stream_holds_all`, `lost_reset`, `lost_stop`, `left_path_unasked`; `stuck`: `unanswered` |
| `master`: `params_ok`, `key_drawn` | `drops`: `no_uni_streams`, `no_requests`; `retry`: `known_key` |

And lawful histories that are owed nothing, `lemma_*_unowed`: `drops`: `misaddressed` (with `lemma_retired_unnamed`); `stuck`: `ack_held_back`;
`clauses`: `token_beside_a_packet`, `late_first_initial`.

## What the audit found

Fixed, each with its critic (docs/rca/2026-12-24-clauses-that-left-room.md): MM-94 `moves`, MM-95 `taken_ok`, MM-96 `resets_apart`, MM-97
`this_turns`, MM-98 `retry_made`/`retry_first`, MM-99 `frame_ok` for NEW_CONNECTION_ID.

MM-110 and MM-112 to MM-121 (docs/rca/2026-12-24-master-refused-and-let-through.md; `due_at` is cl-owes's MM-100, and its text): `addressed`, `opened_by_one`, `owes_streams`, `NewId`, `addrs`,
`tokens_ok` (made on phase-cl-quicens2), `id_made_at`, a stopped server, `remembered`, `params_ok`, `retry_once`. O2, O4, O6, O7 and O8 of the first pass are among them.
`critic/used.rs` has the too strict ones each on one history: what was asked wrongly is not asked there, and the breach is still refused.

Closed: **O2** (`tokens_ok`: cl-quicens2 took out the clause on two IDs with one token, by ruling, and has no ID given twice in its place) and
**O3**: `retry_apart` and `retry_once` are no RFC's own sentence (they follow from RFC 9000 §17.2.5.1 and §5.2), and the server is proved to
meet both, in `accounts_proved`: `retry_sent` looks the ID up in the table (`lifted::lemma_lift_apart_id`), and a turn takes one datagram, so
no other Retry and no connection comes of the Retry's turn (`once::lemma_lift_once`).

Open (carryover `cl-witness-audit`, and `cl-slot-unopened` for the last):

- **O1** a second datagram taken in the turn a connection was born in is owed nothing, and `this_turns` lets no packet of it be opened then.
  Our server takes one datagram a turn. Another's may only pass it over, which its client cannot tell from a loss on the way.
- **O5** a server may take an Initial and also answer it with a Retry; the client then drops the Retry (RFC 9000 §17.2.5.2) and nothing is lost.
- **O9** `id_made_at`: a spare of a pool may stand for more than one of its IDs. Two parts of a pool are drawn for by two timer units; that
  they take different spares is not said by `drew_at`, as each unit has a redrawn pool of its own there.
- **O10** `gone_ok`: a connection that broke a rule, or that we close, may go three PTOs later with its CONNECTION_CLOSE never sent though it could have
  been. `asleep_ok` and `moves` owe the close, so only a server that is busy all that time gets by. To close it, `end_at` would begin at the
  close sent, or where none can be.
- **O11** nothing has a server that was asked to stop send a GOAWAY (RFC 9114 §5.2, SHOULD), nor keeps it from closing with H3_NO_ERROR
  right after it while requests are unanswered.
- **O12** a server that refuses a connection with CONNECTION_REFUSED (RFC 9000 §5.2.2, SHOULD for no room) has no ground for that close. Ours
  drops the Initial or sends a Retry.
- **O13** `owes_streams` asks for credit once half of it is used, so a client may have as few as 50 request streams at a time, where RFC 9114
  §6.1 SHOULD has 100.
- **The server breaks `received_ok`**: docs/rca/2026-12-24-slot-before-open.md.
- MM-90's proof over the lives, MM-91 and MM-93 are open as cl-mastercheck has them.

## Needed of other crates

None. quic has the Initial with a token (`protect_token::theorem_unprotect_token`): `get/token.rs` builds the client's second Initial from it,
so `retried::comes_back` is met by bytes (`token::lemma_comes_back`) and W1's one premise over W2 is that the first
datagram is an Initial without a token (`retry_run::first_initial`), which RFC 9001 A.2's is.

## Where it stopped (2026-12-24)

Witness3 has cl-quicens2, cl-fed and phase-srv-int 4ac9de577, and `retry_once` proved (O3). `scripts/prepush.sh -k shell quictls quic h3`
on 119dd94c4: the tests, ct-check and five seeds of each crate pass, and every gate but rfc-quantity, red for three digests that are
cl-fed's (allowed_qs_superseded_err, allowed_qs_key_changes_err, allowed_qs_tp_err) and left to the merge. Highest of five seeds: shell
6,642,175 (`master_proof::lemma_clocked_unit`), quictls 6,909,338 (`QuicServerG::tls_step`: the next clause on it should split it first),
quic 6,790,782 (`Connection::collect_frames_b`), h3 5,790,847 (`request::run_b`). `scripts/verify.sh`, mutants (beyond their registry and
types) and interop were not run. Who adds a conjunct to `accounts_proved` also adds it to
`retried::lemma_proved` and `get::whole::lemma_proved_each`.
