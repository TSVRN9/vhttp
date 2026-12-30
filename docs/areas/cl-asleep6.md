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

- **`owes_wide` of a client that moved.** No lemma yet. phase-cl-recpaths5 (00881ffac) is merged.
  Read off the code, not proved: no server bug. Every way onto the active path asks (`on_path_response` while two probe draws are left,
  `after_one_rtt` on the next packet, `migrate`'s `fresh`, the fallback in `timers`); a pending challenge has no deadline until it is
  sent (`path::take_challenge`); one sent padded ends the duty. `challenged(.., true)` counts an answer the server dropped as late,
  but then a clock read between the deadline and the answer has moved `current_path` off `x`, so no debt for `x` follows; with no
  such read, the server takes the answer too (`receive` runs no timer first).
  Proof wanted, at a clock read of an open connection, `q` the active path, `x` its address and `current_path`:
  1. The road: `road_upto::road_view` at that view (`road_upto::lemma_road_rtts`, from `road_step`, `rtts_step`, `road_upto(0)`;
     phase-cl-recpaths5 has `road_step` open). Take it as a `requires`.
  2. Sent: `q` has no owed challenge (`v_paths_out`, where `may_reach` and `tracked < N_DATA` make `path_fits` true: that tie is not
     there). `v_paths_out` also asks `path_fits` of `cwnd` and the burst, which `room_on` states of the acts.
  3. Validated: an answered `x` has `q` validated (`paths_valid::lemma_paths_same`, but where `answers_kept` fails).
  4. Width: `q.mtu_ok` implies `carried_full(x)`; a challenge `q` waits on went to `x` in an act, padded as `q` has it. No lemma.
  5. The second validation: `q` active is `path_unprobed` only if no 1-RTT packet without a PATH_RESPONSE came from `x` since the
     answer (`came_after`). quic has the step (`conn_paths::conn_probes_kept`: unprobed only with both probe draws spent) and
     `after_one_rtt`'s ensures; nothing carries it to the datagram or the run.
  Each of 4 and 5 is a walk over every unit kind, of the size of `paths_valid`.
- **`told_retire` of a moved client.** The next narrowing is cl-asleep4's: the last packet's NEW_CONNECTION_ID repeats a sequence number
  received before (or 0, which no frame need have brought). A new number brings an unused ID, so nothing strands. It needs: `conn_inv`,
  `received_cids` is within 0 and the numbers of the NEW_CONNECTION_ID frames of `rx_log`; the frame step, a `strand_active` comes only
  of a number already received; that carried through the frame loop, the datagram, `quictls` and `shell::gone_told`. It narrows the excuse
  for a moved client that repeats a frame only, so it was not taken before the two above.
- `unshown`'s other arms: the loose 2^31 count, `token_came`, `asked_path`, `went_still`.
- `Close` of a connection that is no longer open: as cl-asleep4 left it, with the ruling it asks for (a ClientHello we refuse).

## Open after the merge of phase-cl-recpaths5 (up to its tip with the new-path datagram's `rtts_step`)

- **Over the cap, `shell::gone_home`:** `lemma_addrs_home` 9.04M and `lemma_addrs_from` 8.42M on seed 0 (both verify at rlimit 4).
  `gone_home.rs` came with phase-cl-goneshut and this branch did not edit it; whether it was under the cap before the merge was not
  measured. `dev.sh` does not predict their cost (an edit it measured 17% cheaper left `quick.sh`'s figure as it was).
- **`proof-callers` red:** `lemma_paths_took`, `lemma_road_transmit` and `lemma_rtts_step` have no caller and are not listed, and
  tools/proof-uncalled.txt is over MAX_UNCALLED. All recpaths'.

## Checked

Seed 0, on the merged tree: `quic`, `quictls` and `shell` whole. `quic` and `shell` failed; the failures are mended and checked by module
(`path_heard`, `conn::timers`, `conn::cids`, `conn_vocab::sat`, `gone_closed`, `rtts_step`), and `shell` whole after that verifies all,
red only on the two `gone_home` costs. `quic` not run whole again. `cargo test` of quic, quictls and shell; textgate, deps, escape, stub,
exec-callers, gates-wired, cost-charge, carryovers, requirements, ask-sites, duvet, check-quotes, acceptance, doclint ok; proof-callers
red. Not run: seeds 1-4 on the merged tree, mutants, ct-check.

Before that merge, seeds 0-4 by `dev.sh`: each fn this branch had changed, largest 74.3% (`shut_silent::lemma_over_still`).
