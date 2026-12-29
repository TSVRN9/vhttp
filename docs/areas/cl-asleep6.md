# cl-asleep6: `lives_asleep_rest`

Takes over from cl-asleep4 (`docs/areas/cl-asleep4.md`, merged here with phase-srv-int 79a1253d5).

## Done

- The merge. One proof seam: integration's fallback reads `p10a::homed_target`, which cl-asleep4's "the fallback challenge changes
  nothing in `timed_out`" did not carry (`conn::timers::lemma_homed_usable`). cl-asleep4's `closing_packet` tests moved to the merged
  signatures.
- `shut_silent::unshown`'s `told_retire` arm is asked only of a client that had not stayed at one address until the clock read
  (`master::stayed_till`): quic ends a connection for retired IDs only where it has two paths (`gone::retire_end`). `lives_asleep_rest`
  is narrower by it; no other statement changed. `gone_told::end_kept` is `end_told` without that arm, and `lemma_over_still` gives it
  unless the connection has `retire_end`.

## Open

- **`owes_wide` of a client that moved.** Not started as a proof. It needs two facts and has neither:
  1. The server's active path is the acts' `current_path` (the road). Of a moved client that is recpaths' road step
     (`road_upto::road_step`), under way on phase-cl-recpaths5 and concluded on no branch at 2026-12-29 20:20. `paths_run::lemma_paths_views`
     and `told_views` give round trips and windows under `dg_held` and `open_carried`, not the road.
  2. A tie from the acts to the second validation, at every view: the active path is `mtu_due` only if no 1-RTT packet without a
     PATH_RESPONSE came from its address since the answer (`master::came_after`). quic has the step half (`conn_paths::conn_probes_kept`:
     a path is left `path_unprobed` only with both probe draws spent) and asks on the next packet and on a path come back or fallen back
     to. Nothing carries it over the run, and nothing ties `challenged(.., true)` to the path's state.
  Read off the code, not proved: no server bug. A pending challenge has no deadline until it is sent (`path::take_challenge`), and one sent
  padded ends the duty.
- **`told_retire` of a moved client.** The next narrowing is cl-asleep4's: the last packet's NEW_CONNECTION_ID repeats a sequence number
  received before (or 0, which no frame need have brought). A new number brings an unused ID, so nothing strands. It needs: `conn_inv`,
  `received_cids` is within 0 and the numbers of the NEW_CONNECTION_ID frames of `rx_log`; the frame step, a `strand_active` comes only
  of a number already received; that carried through the frame loop, the datagram, `quictls` and `shell::gone_told`. It narrows the excuse
  for a moved client that repeats a frame only, so it was not taken before the two above.
- `unshown`'s other arms: the loose 2^31 count, `token_came`, `asked_path`, `went_still`.
- `Close` of a connection that is no longer open: as cl-asleep4 left it, with the ruling it asks for (a ClientHello we refuse).

## Checked

Seed 0: `quic` and `quictls` whole, once, for the merge (one failure, `lemma_probed_timeout`, mended and checked alone; `quic` not run
whole again); `shell` by module: every one the merge or this changed. Seeds 0-4 by `dev.sh`: each fn changed here, largest 74.3%
(`shut_silent::lemma_over_still`). `cargo test` of quic, quictls and shell; textgate, proof-callers, duvet, check-quotes, deps,
escape, stub, exec-callers, gates-wired, cost-charge, carryovers, requirements, ask-sites, acceptance. Not run: a whole `shell`, mutants,
ct-check.
