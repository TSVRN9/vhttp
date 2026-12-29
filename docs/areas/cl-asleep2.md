# cl-asleep2: removing `lives_asleep_rest` from `assembly::unproved`

The premise is **not removed**. This area continues cl-close-asleep and takes over the lift2 branches.

## Step 1: the four lines of work on one tree
`phase-cl-lift2-moves` (with cl-lift2-hs's newer head) and `phase-cl-close-asleep` had gone separate ways after 8e1536404; both are merged
with `phase-srv-int`. What the premise now leaves out is the union of the two: of an open connection, `settled_duty` (with `rest_credit`'s
credit), `uses_hs::hs_settled`, `queued_duty`, and of one not queued `rested_duty`.

What the merge needed, none of it a change of statement:
- `quic`: `road_early::lemma_early_crypto_gone` unfolds `v_rec_room_for`.
- `shell`: the waits before the client's first Handshake packet (`home_first_wake`) ask `settled::slot_waited`, as the other wakes do;
  `resting::lemma_rested_told` asks `wrote_last`, which `uses_rest::lemma_wrote_of` gives; two proofs split or put on their own prover;
  `owed::lemma_step_known` was 11.6M and hides `server_ok_run` now (1.4M).

## Step 2: closed connections (`cl-close-asleep/closed.patch`, applied)
Of a connection that is no longer open and shows none of its end, the premise now asks for no `Tls`, `Read`, `Fin` or `Reply` duty only when it
is over for one of the reasons of `shut_silent::unshown`: the client's reset token came, its last packet retired the IDs, a packet number space is
spent, a challenge has no answer, or it went still. For every other one the duty is proved absent (`lemma_silent_owes_none`).

## Step 3: queued connections with recovery's queue empty (`cl-close-asleep/queued.patch`, applied)
Of an open connection, queued or not, whose client had not moved and whose recovery queue holds no record (`uses_rest::again_owed`): what
`resting::again_duty` names is not owed. With a record waiting it may be (row moves-lost-queue).

## Not merged, and why
- `claude/lift2-echo-done-duty-nigzee`: the record bound (`home_fits::lemma_tracked_any`); only the carryovers rows conflict.
- `phase-cl-lift2-stream`: conflicts with the change of `reset_corner` that `phase-srv-int` already has. It is about `resets_answered`.
- Unverified patches: `docs/wip/lift2-stopclose.patch`, `lift2-settle.patch`; `cl-close-asleep/queued.patch` on
  `claude/cl-close-asleep-proof-dq1pc6`; `cl-lift2-wip-{self,shut}.patch` on `phase-cl-lift2-stream`.

## Left of the premise (row moves-lift)
The duties `lifted` does not name; those of a queued connection or a moved client that rest on the work left; those of a connection that is
no longer open; and row moves-lost-queue.

## Row moves-lost-queue (read off the code, nothing built)
Counting a queued connection with records waiting as in hand (`moves::keeps`) is not enough by itself: `master::rounds` gives `Stream` and
`Crypto` one round, 1024 turns, and a backlog step takes one record where the queue may hold 1024, each pump 204 good turns apart. So the
server has to take more records in one turn (within `cost_ok`), or not leave them for the backlog. That is a change of `quic`'s pump.

## The history and `carryovers.sh`
The ratchet walk reads every commit of the branch, and `phase-cl-lift2-moves` has one (0a6e1fb2d) whose `carryovers.tsv` has a row broken over
two lines, which the walk then takes for a row that was deleted. A branch that contains that commit cannot pass; the handover commit is
therefore on a history without it.

Handed over at 794dfb118 (was eaf6956e9 on phase-cl-asleep2, before its attribution lines were stripped): quic, quictls and shell whole on seed 0, the changed modules on seeds 1 to 4, cargo test, the cheap gates.
Not run: ct-check (the exec code changed is what the merged branches bring), interop, mutant runs.

phase-srv-int up to 4b294e2dd merged in and handed over at 86ea8ba47, with the same checks and h3 whole on seed 0.

Step 2 handed over at c2fd82b1e: shell whole on seed 0, its changed modules on seeds 1 to 4, cargo test, the cheap gates, the mutant registry.

Step 3 handed over at d2acf6b6a: its changed modules and their direct users on seeds 1 to 4, shell whole on seed 0 but home_over (then fixed and checked by module), cargo test, the cheap gates (carryovers.sh complains only of the roadmap cell of phase cl-asleep2, the merge's to fill).

## The packet counts of `unshown` (cl-asleep4-spent)
The arm is now `count_of >= spent_count(k)` of a connection that is not `spent`, so of no spent one does the premise ask. `spent`'s 1-RTT arm
was not too wide after all (2026-12-29: `pn_len_ok` stops at 2^31 before any acknowledgment; see the RCA's end). **Open:** that a connection which quic ended for want of a number is `spent`
is not proved. `quic` ends one at `v_tx_live(k) && v_no_pn(k)`, which is what `spent` says, but `spent_all` keeps only the count of the log.
To close it: (1) `quictls::ends` and `shell::gone` keep `v_no_pn(k)` of a space that was live, not `spent_all`; (2) for 1-RTT, quic's largest
acknowledged number is named by an ACK frame of the life (`top_named`); (3) for Initial and Handshake, keys live in quic are not `discarded`
by the acts, and `sealed` (datagrams) counts as many as the packets numbered. `master::gone::end_told` has the same arm and the same gap: it
accepts the drop of a connection with 2^31 1-RTT packets sent, acknowledged or not.
