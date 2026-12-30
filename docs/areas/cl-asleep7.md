# cl-asleep7: `lives_asleep_rest`, `owes_wide` of a client that moved

Takes over from cl-asleep6 (`docs/areas/cl-asleep6.md`, merged with phase-srv-int 2e407c31f).

## Done

- **Item 5, the second validation.** `quic` `conn_inv` now says an open connection's active path waits for no second validation
  (`conn_paths::act_probed`), so every view of a run has it; no walk over the run was needed. It was not so: a datagram that answered
  three challenges spent both probe draws and left the third, active, path unprobed (docs/rca/2026-12-30-third-answer-unprobed.md;
  test `path_given_up::the_third_answer_on_the_active_path_gets_its_second_probe`). The server now runs `ask_moved` at the end of
  such a datagram. No `requires` added on an entry point: the datagram path keeps the invariant conditionally.
- **`lives_asleep_rest` narrower by `uses_rest::wide_duty`.** An open connection owes no `owes_wide` challenge at a clock read where
  its active path is validated, has no challenge drawn and unsent, and no Handshake packet showed its width
  (`paths_wide::lemma_wide_left`). No `road_step`, `answers_kept` or tie of `current_path` to the road is asked: the excuse is stated of
  the path the slot's table holds for the address.
- `rewrite_active` split (9.33M on the merged tree).
- Merge seams of `phase-cl-asleep6` into `phase-srv-int` (no statement changed): the datagram that ends a connection
  (`ending_heard::cuts_here`) in `paths_fits_run`, `paths_met_run`, `gone_paths`, `gone_paths_took`; an eviction of the second packet
  (`ld_run::evict_recs`) in `paths_quiet`; a `hide(pipe_mid)` in `quictls` `closing` that crashed the whole-crate check.

## Choices

- The probe is run at the datagram's end (RFC 9000 §8.2.1 "MUST perform a second path validation"), as quinn and ngtcp2 keep a path's
  validation pending until a packet can carry it; a path that failed its probe is not probed again here.
- `shut_silent::unshown` has no `owes_wide` arm; "take the arm out" is read as narrowing the premise `lives_asleep_rest`.

## Open: what is left of `owes_wide`

Of a clock read of an open connection, the challenge for `current_path` is still asked by the premise where:

1. the path the table has for that address is not the active one, or the table has none (the road: `road_upto::road_view`, from
   `road_step`, which is phase-cl-recpaths5/6's);
2. that path is not held validated (needs `paths_valid::lemma_paths_same`, but where `answers_kept` fails);
3. a challenge is drawn and not sent (`Path::owed`): `v_paths_out` needs `path_fits`, whose tie to `may_reach` and `tracked < N_DATA`,
   and to `cwnd` and the burst (`room_on`), is not there;
4. a Handshake packet from the address showed the width (cl-asleep8's case).

`owes_challenge` and `owes_left` are as before.

## Also open

- `told_retire` of a moved client, and `unshown`'s other arms: as in cl-asleep6.
- proof-callers: `paths_wide::lemma_paths_wide` and `lemma_wide_asked` (quic) still have no caller.

## Checked

Seeds 1-4: the modules changed here (quic `conn::{rx,cids,api_impl,took,accept,timers,tx_build,api_lemmas}`, `path`,
`api_spec::{path_run,conn_paths,conn_vocab::sat,ld_path}`, `api::conn`; quictls `closing`; shell `paths_{wide,fits_run,met_run,quiet,
q_ack,heard,pumped}`, `uses_{rest,held}`, `gone_{paths,paths_took,first,tls}`, `woven`), each under 8,000,000. Seed 0: quictls whole;
quic whole but for `rewrite_active`, split after; shell whole in four groups of modules (`--verify-only-module`), because the one run of
the whole crate is killed for memory (about 12.8 GB) after it reports. Over the cap on the merged tree, split: `lemma_held_run`,
`lemma_there`, `lemma_dg_held`, `lemma_dg_new`, `lemma_pg_of`. `cargo test` of quic (`test-support`), quictls and shell passes.
