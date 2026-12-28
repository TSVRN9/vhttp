# Area: landing the TLS work (phase-cl-tlsland)

One head on top of integration (phase-srv-int) that holds phase-cl-halfrtt (28eb2694d, with phase-cl-tls8446 in it). No new
clause is the goal: the clauses are C1, C2, C4, B1, B2, B4 and B5 of the master theorem, as halfrtt proved them
(docs/areas/cl-halfrtt.md, cl-tls8446.md, docs/design/half-rtt.md).

## How the merge was resolved

- Where both sides split the same proof, integration's split stays (cl-incr.md) and halfrtt's clause goes into it:
  `recovery_inv.rs`, `cids.rs`, `tx_record.rs`, `tx_build.rs`, `sat.rs`. halfrtt's twins are gone.
- `quictls/src/qsg/accept.rs` is halfrtt's: its split is finer, and it proves more of the fresh server.
- A space that may send (`tx_live`, `tx_open`) is not one that may receive (`live`); lemmas about packets sent say `tx_live`.
- `Server::part` reads the clock on halfrtt, so it is a turn. `turn_events_ok` holds the old "the history only grows";
  `part_quiet` states the rest of what its ensures said (sends alone after the clock and the pool; the clock it leaves).
- Integration's turn has two halves and one draw of two pools, so a unit no longer runs right after the draw. `unit_in_turn` says
  which part of the last draw a unit runs on: a timer's on the first pool (`first_drawn`), or once more on what its unit left of
  it (`again_of`); a backlog step and a datagram on the second (`pool_drawn`). It replaces integration's `on_clock` (it says that
  too). Only a deferred unit may name either pool: it ran on neither.
- `crates/shellmodel/src/master.rs`, `master/` and `docs/master-theorem.md` are halfrtt's files, taken as they are: phase-cl-theorem
  owns the statement.

## For the reviewer: the rfc-quantity digests

The gate asks for 11 roots again. The diff is over all the fns each digest covers (the gate's own walk).

| Predicate | What changed in it or in what it reaches |
|---|---|
| `quic::api_spec::p4d::allowed_open_1rtt_err` | The predicate: a fifth argument `late` allows KEY_UPDATE_ERROR for a packet opened with old keys though newer keys opened a lower packet number (RFC 9001 §6.4) |
| `tls::client_hello::allowed_ch_err` | `rfc_client_hello`: two host_names give illegal_parameter (RFC 6066 §3, RFC 8446 §6) where they gave decode_error; `rfc_server_name` and `rfc_sn_list` keep every name, new `rfc_host_names`, `sn_first`, `rfc_sn_twice` |
| `tls::negotiate::allowed_negotiate_err` | `rfc_select_chain`, `chain_ok`: a fourth pass. The fallback chain without SHA-1 comes before one whose SHA-1 schemes are offered (RFC 8446 §4.4.2.2). The predicate's text is the same |
| `tls::api::allowed_tls_err`, `tls::hs_exec::allowed_step_err`, `quictls::api_spec::qs_ensures::allowed_qs_feed_err` | Only the two rows above, which they reach |
| `tls::ch_parser::field::pick_allowed_err` | Only `ch_pick`: the branch for two host_names, in the order of `rfc_client_hello` |
| `quictls::api_spec::qs_ensures::allowed_qs_tp_err` | Only `conn_step_accept`, which says more of a fresh connection (nothing written or received, Open, `hs_fresh`) |
| `quictls::api_spec::qs_ensures::allowed_qs_superseded_err`, `allowed_qs_key_changes_err` | Only the pinned invariant `qsg_core_ok` and its parts (it now ties the state to TLS's record, `told_*`, `qsg_calls_ok`, `qsg_done_ok`), and for the second the contracts of `feed_tls` and `feed_read` |
| `quic::crypto_stream::crypto_allowed_err` | Only the ensures of `retire`, `on_crypto` and `on_crypto_c`, which say more (`history`, `arrived`) |

## State

Done: the merge holds integration at 42a451568, every fn of tls, quictls, quic and shell is under 7,000,000 on five seeds, and ct-check passes. The commit
with the `Ready:` line lists the contracts that changed and what has not run. Open for the reviewer: the 11 digests above, and one CT row of TRUSTED.md
whose text is wider (halfrtt's `quic::pkt_ct` roots). Next to this work, phase-cl-theorem changes the same crates; it was not merged here.
