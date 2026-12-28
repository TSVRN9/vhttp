# cl-redteam: the master theorem read by someone who wants to get past it

What was asked of each clause of `crates/shell/src/master.rs`: which lawful server fails it, and which bad one meets it. Fixed in the text, with a critic each:

| Finding | Kind | The clause now | Refused by |
|---|---|---|---|
| MM-164 64 Initials from forged addresses excuse refusing everyone else | too weak | `crowded` asks that all but 8 of those in the way were `shown` | `critic::begun::lemma_crowded_by_strangers_rejects`, `lemma_one_initial_rejects` |
| MM-165 no idle timeout, or an endless one | too weak | `params_ok`: at most `idle_most()`, ten minutes | `critic::begun::lemma_never_idle_rejects` |
| MM-166 the bytes of connections that have ended | too weak | `held_for`: no more connections counted than lives not over | `critic::peak::lemma_bytes_of_the_dead_rejects` |
| MM-170 the idle wake without the PTO's backoff | withdrawn: the server was at fault (row mm-idle-endless) | `idle_at(.., true)` | `lemma_idle_with_backoff_rejects` |
| MM-171 a handshake past its deadline is never given up | too weak | `woken_by`: no wait begins with one | `critic::slept::lemma_kept_past_deadline_rejects` |
| MM-172 connections closed for a refused ClientHello from forged addresses excuse refusing everyone else | too weak | `tls_over`: TLS answered `Complete` | `critic::begun::lemma_one_initial_rejects` |
| MM-101 a piece owed for each few bytes of credit | too strict | `able`: `kept_back` (cl-owes3's form of `dripping`, joined at the merge) | `critic::held::lemma_short_pieces_owed_rejects`; the breach: `lemma_few_pieces_rejects`, `lemma_long_piece_kept_rejects`, `critic::held_bytes::lemma_waits_for_nothing_rejects` |
| MM-102 a packet owed though the table of those in flight is full | too strict | `may_go`: `tracked` below `N_DATA` | `lemma_full_records_owed_rejects`; `lemma_table_with_room_rejects` and `lemma_empty_record_excuse_rejects` say that with fewer in flight there is room |
| MM-86, MM-91, MM-93 (cl-mastercheck) | too strict | `frame_ok`, `may_close`, `amp_ok` | `lemma_retired_ids_count_rejects`, `lemma_invalid_token_no_ground_rejects`, `lemma_token_validates_nothing_rejects` |

RCA: docs/rca/2026-12-26-lawful-closes-refused.md for MM-170, MM-86, MM-91, MM-93;
docs/rca/2026-12-26-deadline-read-and-ignored.md for MM-171; docs/rca/2026-12-26-crowded-by-strangers.md for the rest. What is now stricter than an RFC is in the list of docs/master-theorem.md.

Narrowed at the landing, where the RFC gave less than the branch took:
- MM-91: INVALID_TOKEN has its ground only while nothing but that close went out ("immediately", RFC 9000 §8.1.2), not until the handshake is complete: `lemma_token_blamed_late_rejects`.
- MM-102: a full record table excuses no PATH_RESPONSE (RFC 9000 §8.2.2: not delayed "unless constrained by congestion control") and no HANDSHAKE_DONE (RFC 9001 §4.1.2: "as soon as"):
  `critic::held_bytes::lemma_echo_waits_for_table_rejects`. Ours does keep a PATH_RESPONSE back: row `echo-held-records`.

RCA of MM-101 and MM-102: docs/rca/2026-12-26-small-pieces-owed.md.

MM-167 to MM-169, and MM-173 and MM-174 in the log of this branch, are what cl-causes landed as MM-155, MM-152, MM-153 and in rows mm-close-hsdone and mm-close-refused: its form was kept at the merge, and the numbers are not used.

`mm-slow-handshake` is closed (cl-conduct2): `master::hs_given_up` refuses a server that, kept busy, goes on with a handshake more than 307 turns past its deadline
(`critic::slow::lemma_serves_past_deadline_rejects`), of a client at whatever addresses; `master::woken_to_shake` refuses the wait set past it that the connection outlived
(`lemma_waits_past_deadline_rejects`). The accepted histories meet both (`lemma_hs_given_up_short`, `lemma_woken_to_shake_too`).

Left open: `mm-wake-paths` (the rest of `woken_by` for a client at several addresses), `mm-stop-told` (nothing is owed after the operator's stop).

Entry points: `Server::turn`, `part` and `stop` have no `requires`; those of `boot` are met by `serve_keyed` (host.rs), as read.
