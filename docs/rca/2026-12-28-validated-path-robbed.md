# A validated path lost its connection ID to an address that had proved nothing (C6)

**Defect.** RFC 9000 §9.3.2: "an endpoint MUST revert to using the last validated peer address when validation of a new peer address fails." Paths A (validated) and B (new, active,
unvalidated) may share one connection ID of the client's while the client uses one of ours on both (§9.5). When that stopped, `split_pair` (crates/quic/src/conn/cids.rs) let the ACTIVE
path keep the ID and took it from A. With no unused ID left, `fall_back_to(A)` then found none and closed the connection. One copied packet from another address, followed by the client's
use of a new ID of ours, was enough.

Five more routes of the class, found by reading each writer of a path's ID:
- NEW_CONNECTION_ID with a Retire Prior To that takes both paths' IDs and brings one new one: `rewrite_active` ran first, and the unvalidated active path took it.
- A path that had lost its ID, validated later, hid an older validated path that still had one: `fallback_target` read only the state, and the connection closed.
- Of two paths not in use, the one the client had just come back to lost the ID, also to an address that had proved nothing, and the client was not followed.
- An unused ID went to the next address heard while the path to go back to had none.
- A split of two validated paths could leave the ID with the one that had not carried 1200 bytes.

**Fix.** A split is by rank (`rank_of`: proven, that is validated with 1200 bytes; usable; neither), among equals the active path, else the one the client's newest packet came on (`part_paths`). The loser takes an unused ID;
if it is the active path and there is none, the connection goes back to a path that has one (`go_home`), which §9.5 asks for. When a retirement leaves the active path unproven and no usable path with
a good ID, the last validated path is served first (`home_first`); so it is when an unused ID is given out while the active path is not usable (`feed_home`). `home_of` gives the last validated path an unused ID, else goes to the newest validated path that has one
(`Paths::last_homed`), and `fall_back_to` closes only when there is none.

**How the theorem missed it.** `path_followed` and `no_fallback` excused a server by a path with no ID, whatever took the ID away. The comment gave the peer as the reason (it retired the ID); the clause did not.
2026-12-27-moved-client-without-a-cid.md read the same excuse a day earlier and narrowed it for zero-length IDs only. Its closing remark called `no_fallback` harmless
for those, and nobody asked it for IDs with octets.

**Class.** C6: a clause excused by the server's own state, not by what the peer did.

**Catch.**
- `home_ids` (crates/quic/src/api_spec/home_ids.rs), in the connection's invariant and in `home_ok`: each ID the handshake's path was ever given, that the client has not retired, is with a proven path now.
- `path_followed`, `no_fallback` and `shell::roads::shut` accept a path without an ID only with `home_ids`, or once the client took back every ID that path had (`taken_back`). `no_fallback`
  also asks that no usable path has an ID and that none is unused.
- Refused, by proof: `lemma_home_ids_rejects`, `lemma_no_fallback_rejects`, `lemma_path_followed_robbed_rejects`, `lemma_fallback_home_rejects` (a revert past a path that has an ID),
  `lemma_none_robbed_rejects` (a packet's split that takes a proven path's ID for one less proven).
- `timed_out` asks who had an ID, and whether one was unused, of the state before the timer (`fallback_home`, `none_before`). First written of the state after it, it let a server spend the last unused ID
  on another path and then revert to an older one, or close. Refused now: `conn_vocab::critic::lemma_reverts_past_the_last_rejects`, `lemma_spends_the_last_id_and_closes_rejects`.
- `dcid_free`: a proven path's ID goes only if retired, or if another proven path holds it. Every step of the connection is proved to keep it.

**Statement.** `conn_step_on_timeout` (`timed_out`), `conn_step_on_datagram` (`rx_followed`), `roads::roads_told`. What they do not yet refuse has its rows: `cl-pathfix-later` (a path validated after the
handshake), `cl-pathfix-new-id` (who gets a new or unused ID), `cl-pathfix-two-validated` (which of two validated paths keeps it), `cl-pathfix-closing` (a revert while closing).

**Evidence.** crates/quic/tests/validated_keeps_id.rs. `the_validated_path_keeps_the_id` and `the_validated_path_takes_the_only_new_id` fail on the code before the fix (closed with path 0 validated);
`an_older_validated_path_with_an_id_is_gone_back_to` closes too when `home_of` is run without `last_homed`.
crates/quic/tests/sweep_paths.rs: `f3_retired_ids_go_to_the_unvalidated_path`, `f5_split_between_two_inactive_paths`, `f5b_two_validated_inactive_paths` failed until this fix. crates/quic/tests/path_split.rs: which path keeps the ID, case by case.
