# cl-redteam: the master theorem read by someone who wants to get past it

What was asked of each clause of `crates/shell/src/master.rs`: which lawful server fails it, and which bad one meets it. Fixed in the text, with a critic each:

| Finding | Kind | The clause now | Refused by |
|---|---|---|---|
| MM-164 64 Initials from forged addresses excuse refusing everyone else | too weak | `crowded` asks that all but 8 of those in the way were `shown` | `critic::begun::lemma_crowded_by_strangers_rejects`, `lemma_one_initial_rejects` |
| MM-165 no idle timeout, or an endless one | too weak | `params_ok`: at most `idle_most()`, ten minutes | `critic::begun::lemma_never_idle_rejects` |
| MM-166 the bytes of connections that have ended | too weak | `held_for`: no more connections counted than lives not over | `critic::peak::lemma_bytes_of_the_dead_rejects` |
| MM-167 a frame never processed forbids the close | too strict | `reason_ok`: `stopped_short` | `critic::closes_lawful::lemma_unread_violation_counts_rejects`; the breach: `lemma_went_on_and_closed_milder_rejects` |
| MM-168 KEY_UPDATE_ERROR needs a packet that parses | too strict | `may_close`: `keys_misused` | `lemma_unread_update_unproved_rejects` |
| MM-169 AEAD_LIMIT_REACHED counts too few, or asks for an update that §6.1 forbids | too strict | `may_close`: `packets_for`, `gen_got < gen_sent` | `lemma_retired_id_uncounted_rejects`, `lemma_update_not_answered_rejects`; the breach: `lemma_update_was_possible_rejects` |
| MM-170 the idle wake without the PTO's backoff | too strict | `idle_at(.., true)` | `lemma_idle_without_backoff_rejects` |
| MM-171 a handshake past its deadline is never given up | too weak | `woken_by`: no wait begins with one | `critic::slept::lemma_kept_past_deadline_rejects` |
| MM-172 connections closed for a refused ClientHello from forged addresses excuse refusing everyone else | too weak | `tls_over`: TLS answered `Complete` | `critic::begun::lemma_one_initial_rejects` |
| MM-173 closed for too few streams before the handshake is complete | too weak (proved part), too strict (`may_close`) | `app_may`: `tls_over` | `critic::closes::lemma_few_streams_early_rejects` |
| MM-174 closed for a refused control stream that was never opened | too weak (proved part) | `app_known`: the open arm is gone | `critic::closes::lemma_unwritten_refused_rejects` |
| MM-86, MM-91, MM-93 (cl-mastercheck) | too strict | `frame_ok`, `may_close`, `amp_ok` | `lemma_retired_ids_count_rejects`, `lemma_invalid_token_no_ground_rejects`, `lemma_token_validates_nothing_rejects` |

RCA: docs/rca/2026-12-26-lawful-closes-refused.md for MM-167 to MM-170, MM-86, MM-91, MM-93;
docs/rca/2026-12-26-deadline-read-and-ignored.md for MM-171; docs/rca/2026-12-26-too-few-streams-too-early.md for MM-173 and MM-174; docs/rca/2026-12-26-crowded-by-strangers.md for the rest. What is now stricter than an RFC is in the list of docs/master-theorem.md.

Left open: `mm-slow-handshake` (a server that never waits may still go on with a handshake past its deadline), `mm-stop-told` (nothing is owed after the operator's stop).

Entry points: `Server::turn`, `part` and `stop` have no `requires`; those of `boot` are met by `serve_keyed` (host.rs), as read.
