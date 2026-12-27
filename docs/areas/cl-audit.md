# cl-audit: bad servers that the master theorem accepted

Each finding is a history that breaks a MUST and that `act_ok`, a duty or `all_opened` let through. The lemma named refuses it now.

| Finding | RFC | Clause | Critic |
|---|---|---|---|
| MM-190 our key update, and the old read keys dropped before the client answered it | 9001 6.1 | `tries_gen` | `drops::lemma_old_keys_dropped_unanswered_rejects` |
| MM-191 a close goes to a second address under an ID that went to another | 9000 9.5 | `packet_allowed`, `id_goes` | `paths::lemma_close_links_paths_rejects` |
| MM-192 (too strict, found with it) the client moves twice, each time with an ID of ours it used before | 9000 9.5 | `id_goes` | `paths::lemma_every_address_joined_rejects` |
| MM-193 a malformed request answered in a later turn | 9114 4.1.2 | `error_known` | `refusals::lemma_malformed_answered_rejects`, `lemma_malformed_get_answered_rejects` |
| MM-194 the second path validation, at 1200 bytes, never made | 9000 8.2.1 | `owes_wide` in `Duty::Challenge` | `debt::lemma_short_validation_enough_rejects`; `lemma_wide_again_rejects` says that a third is not asked for |
| MM-195 an Initial packet processed behind a Handshake packet of the same datagram | 9001 4.9.1 | `keys_gone` in `act_ok` | `acts::lemma_initial_behind_handshake_rejects` |

Read and left as they are:
- The excuse for a short PATH_CHALLENGE (`sent_allowed`, `roomy`) counts with `bytes_from`, the limit with `bytes_for`. They differ only by datagrams to an ID that the client
  was not told yet; an excuse takes the lower count on purpose (skill theorem-clauses, "From cl-recov2").
- MAX_STREAMS over the limit, a frame in a packet that may not have it, `retire_prior_to` past the number: `frame_wf`, `frames_sendable` and `protect_ok` in quic have them.

MM-194 and our server: `on_path_response` starts the second validation, or `after_one_rtt` with the next 1-RTT packet on the path, when one packet answered more challenges than the turn
has random data for (`chal_used`). So the duty waits for a packet after the answer (`came_after`). It is a premise only (`lives_asleep`); the lift needs row dq-second-probe.

## Can the premises of `assembly::unproved` hold past boot?

Five of seven: yes. `acts_allowed`, `packets_opened`, `errors_answered`, `resets_answered` and `given_answered` are parts of `accounts`, so each history that the statement takes meets them
(`premises::lemma_no_more_than_accounts`); for a served GET, with datagrams for a life that was there and one that began it, `premises::lemma_vacuous_past_boot_rejects`. A premise stronger than the statement would break that lemma.
`lives_asleep` and `replies_due` read the server's views: open (row audit-schedule-met). The first is known to be false of some lawful runs (docs/master-theorem.md, "What is left").

MM-195 and our server: quic's gate reads the connection as the packets before left it (`Connection::packet_in`: the first Handshake packet taken ends `live(Initial)`; `close_on_error` comes after them), so the late Initial is
dropped. Of `Opened` acts `live_rx::opened_live` has it over the lives; of `Refused` ones it is not lifted (row audit-late-initial); the duty to open what came does not ask for it (`misplaced`).

## Open: a server that forgeries never stop

RFC 9001 §6.6 has a server close once more packets failed authentication than the integrity limit, 2^52. The statement lets it close and does not make it (`debt::lemma_forgeries_without_end`, called from
`critic::lemma_open_findings`; row audit-forgeries). Ours closes (`quic::api_spec::p4d`, `allowed_aead_limit_err`). A duty needs a lower count of the packets that surely failed; `packets_for` less `packets_opened` is an upper one: it has also
those that came before their keys, and the copies.

## Open: a client that vanishes keeps its slot

RFC 9002 §6.2.1: "The total length of time over which consecutive PTOs expire is limited by the idle timeout." The statement, and our server, take three times the PTO *with its backoff* as the least idle timeout, so each probe that a silent client does
not answer moves the timeout past the next one (`slept::lemma_silence_without_end`; crates/quic/tests/vanished_client.rs, where the connection is open a day later; row audit-silent-client). A fix is written down in
docs/rca/2026-12-27-backoff-outruns-idle.md and not made: it lowers the bound that `gone_waited` ensures, and no ensures is weakened without the coordinator's word.
