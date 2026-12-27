# cl-audit: bad servers that the master theorem accepted

Each finding is a history that breaks a MUST and that `act_ok`, a duty or `all_opened` let through. The lemma named refuses it now.

| Finding | RFC | Clause | Critic |
|---|---|---|---|
| MM-190 our key update, and the old read keys dropped before the client answered it | 9001 6.1 | `tries_gen` | `drops::lemma_old_keys_dropped_unanswered_rejects` |
| MM-191 a close goes to a second address under an ID that went to another | 9000 9.5 | `packet_allowed`, `id_goes` | `paths::lemma_close_links_paths_rejects` |
| MM-192 (too strict, found with it) the client moves twice, each time with an ID of ours it used before | 9000 9.5 | `id_goes` | `paths::lemma_every_address_joined_rejects` |
| MM-193 a malformed request answered in a later turn | 9114 4.1.2 | `error_known` | `refusals::lemma_malformed_answered_rejects`, `lemma_malformed_get_answered_rejects` |
| MM-194 the second path validation, at 1200 bytes, never made | 9000 8.2.1 | `owes_wide` in `Duty::Challenge` | `debt::lemma_short_validation_enough_rejects`; `lemma_wide_again_rejects` says that a third is not asked for |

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
