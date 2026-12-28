# cl-holesends: four holes in the master statement (found by reading at 47b03bd89)

Work stopped on 2026-12-28 at a usage limit. NOT ready: the four branches' work is merged on phase-cl-holesends, and the
merged tree has not been verified as a whole. No `Ready:` commit.

## Done (per hole; checked with scripts/dev.sh only, mostly seed 0, each before the last merges)

1. PADDING listed as a frame (RFC 9002 2, 7): `frame_ok` refuses it, `pads_counted` proved of every life; our transmit path
   never writes it (5cc4f41c3).
2. ACK+PING loop (RFC 9000 13.2.1): `pings_due` in `sent_allowed`, `pings_kept` in `recovery_proved`, proved of the server;
   `lemma_ping_loop_rejects`, `lemma_ping_bounds_rejects` (f02a1ecc9).
3. Burst restart at each `Lost` (RFC 9002 7.7): `burst` restarts only if nothing in flight left since the clock read
   (`flew_now`); `lemma_burst_by_each_loss_rejects` (51e99c2a7). Server fix: a timer opens a new allowance only if it declared
   a loss or a PTO expired (a637e1983).
4. Number space starting anywhere (RFC 9000 12.3): `packet_allowed`, `numbers_rise` ask 0 first, proved of every life
   (6c1c8e2d6).

## Left

- Hole 3: the burst clause is not proved of the server's lives (`recovery_proved` has none);
  docs/design/burst-allowance.md may still say any due timer opens an allowance (4a9b633a1 changed text there; check).
- Hole 2: `critic::get::lost::lemma_probe_from` and `critic::timers::lemma_backoff_outlives_keys_rejects` unverified
  after the merge.
- All: no run of the merged tree; seeds 1-4 of most changed modules; `quick.sh` of quic, quictls, shell; cargo test; the
  cheap gates; textgate pins.
- RCA in docs/rca/ (class: the statement judges by what our transmit path writes, or by a count that any single act
  restarts) is not written. One carryovers row (cl-holesends) is open for all of the above.
- The requires/ensures that read differently are not yet listed for the handover; take them from the commit bodies and
  `git diff e1c05bfa0`.

## Next step

`scripts/quick.sh quic`, then `quictls`, then `shell`, on this head; fix what is red; then the burst clause over the lives.

## For the merge

`scripts/carryovers.sh .` is red on the pushed merge subjects "Merge branch 'phase-cl-holesends' .. into cl-holesends-N"
(made by `git pull` between the four worktrees): it says they name no phase. They are pushed and cannot be reworded, so the
row check has not run past that point.
