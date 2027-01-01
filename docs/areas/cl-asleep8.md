# cl-asleep8: `lives_asleep_rest`

Takes over from cl-asleep6 (`docs/areas/cl-asleep6.md`). The branch starts at its tip 7de3f4530; phase-srv-int is not merged here
(merging it gave six conflicts, left to the integrator).

## Done

- **The Handshake case of the width half of `owes_wide`.** `paths_wide::lemma_paths_wide` now gives, of each path the server holds to
  carry 1200 bytes, `!owes_wide(h, cfg, l, a, x)` for its address `x`. No statement changed and no server bug was found.
  - `quic`: `path_run::run_may` says of a path's history that a `Validated` event (the handshake) has no `Asked` unpadded before or after
    it (`ask_fits`); `lemma_hs_wide`, `lemma_validated_wide`. It holds because one path only is ever held until the handshake is
    complete (`conn::parts::wf_solo`, now over every path ever held), and that one has asked nothing (`path::lemma_unasked`).
  - `shell`: `amps::narrow_held`, a conjunct of `amp_told`: a challenge sent in a datagram under 1200 bytes is on a path whose history
    is not `asks_wide`.
- Two fns over the cap, both mended: `Paths::answer_at` takes one borrow of its entry (106.6% on seed 3, 48% after);
  `conn::cids` `rewrite_active` is split into `rewrite_fresh` and `rewrite_held` (115% on seed 4, under 25% after). `fresh_dcid` now
  ensures that a false return changed nothing.

- **The `told_retire` arm of a moved client.** `unshown`'s arm is now `told_retire_again(a)` (with the same "had not stayed"): the last
  packet opened has a NEW_CONNECTION_ID that retires IDs and repeats a number or an ID the client had given before it
  (`master::gone::repeats_at`, RFC 9000 §5.1). A connection left without an ID by a frame that brings a new one does not exist: the
  new one is unused unless it became the current one. No server bug was found and no exec code changed for it.
  - `quic`: `cids` (an unused ID stays after `on_new_cid` unless the new one is current; `gone` numbers were received),
    `conn::cids::id_stuck`, `frame_stop::frame_repeats`, `rfc_conn::pkt_retires_again` in `conn_ends_last`,
    `rfc_tokens::lemma_closed_again`.
  - `quictls`: `resets::last_retires` also says `pkt_retires_again`; `ends::call_over` keeps the client's first ID.
  - `shell`: `gone::retire_end` says it; `gone_told::lemma_again_told` takes it to the acts, `blind_gone::lemma_again_blind` to the
    acts without recovery's; `shut_silent::lemma_logs_again`.

## Checked

`dev.sh`, seeds 0-4: `quic` `path`, `api_spec::path_run`, `conn::{accept, parts, api_lemmas, cids, hist, rx, rx_gone, timers,
tx_build, tx_commit}`; `shell` `amps`, `paths_wide`. Seed 0 by module run: every `shell` module that reads `amp_told`. `cargo test` of
quic, quictls and shell; textgate, deps, cost-charge, exec-callers, ask-sites, gates-wired, stub, requirements, duvet, acceptance ok.
Item 2, seeds 0-4 by module run: `quic` `cid`, `cid_evict`, `conn::{cids, rx_frames, frame_stop}`, `rfc_conn`, `rfc_tokens`; `quictls` `resets`, `ends`; `shell`
`gone`, `gone_told`, `blind_gone`, `shut_silent`. Seed 0: `quic` `conn::{rx, rec_ack, api_impl}`, `conn_vocab::{sat, critic}` and the `shell` users of what
changed. `requirements`, check-quotes and duvet are ok; the ratchet walk cannot run in a shallow clone.
Red as before this branch: proof-callers (recpaths', see cl-asleep6). Not run: crates
whole, mutants, ct-check.

## Open

- `unshown`'s other arms. None narrowed. What each needs, read off the code and not proved:
  - `asked_path` (the one worth most: one lost challenge excuses a client for good, though it answered every later one). The narrowing
    is "the newest challenge sent to `x` has no answer". quic keeps one pending challenge a path, and `gone_told::lemma_path_asked` has
    it; `amps::amp_told` ties each event of a path's history to some act (`ev_at`) but not their order, nor each PATH_CHALLENGE act back
    to an event, also of a path since dropped. Both ties are new conjuncts of `amp_told`, over every unit kind. The narrowing that
    `told_retire` got (not of a client that had stayed) is not sound here as read: the only path is challenged again where its MTU
    failed (`needs_mtu_probe`, `conn/cids.rs` `after_one_rtt`), and may then fail.
  - The loose count. Only 1-RTT is open (below 1-RTT, `!spent` already leaves only a space the acts show as done). It goes if the
    close is for `conn_pn_spent` (quictls `end_ground` has it) and `master::untold` follows: needs that no ACK processed names a number
    over `largest_acked` (the converse of `named_told`; a packet that closes mid-way included), that the numbers have no gap
    (`numbered` has it), and `over_told`'s `spent_all` replaced by that fact, carried while Closed. No client reaches it in practice.
  - `token_came`: could ask that the token was given before the datagram came. quic's log of packets has no place in the history, so
    the order must be kept from the step that drains (`state_told`, every unit).
  - `went_still`: `idle_up` and `closes_free` are the RFC's own silent end and MAY-close; nothing to narrow seen.
- What `told_retire_again` still holds: a client that sends a NEW_CONNECTION_ID again (a lawful retransmission of a lost frame, or a
  reuse) in the packet that leaves the server without an ID. Closing it needs a fact about what the server held before that packet: a
  frame that was processed before has already retired what it asks to retire.
- `dev.sh` reads `api_spec::conn_vocab::sat::lemma_sat_open_inv_zd` over the cap, at the start of this work and now; the module run passes it.
- `paths_wide::lemma_paths_wide` still waits for its caller (`owes_wide`, cl-asleep7).

## For the reviewer

Requires added, each met by its caller's proof: `Paths::set_validated` (`path_run::asks_wide` of the path's history),
`Paths::take_challenge` (a path the handshake validated is challenged padded only), `Connection::take_path_frames` (the same),
`path::lemma_quiet_push` and `rx::lemma_path_event`; `rx_gone::validate_closed_b` asks `!old.complete` in place of "every path held is
the handshake's". `conn::cids::rewrite_held` and `rewrite_fresh` are new halves of `rewrite_active`, whose contract is unchanged.
Specs that read differently: `path_run::run_may` (+`ask_fits`), `path::quiet` (every `Started` comes after an answer, not only the
trace as a whole), `parts::wf_solo` (over `ever`), `amps::amp_told` (+`narrow_held`). Each is stronger.
