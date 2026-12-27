# cl-final: the master theorem put together

`Server` ensures `master::master` of its own history, account and measurements. What is not proved stands in one place, `assembly::unproved` (crates/shell/src/assembly.rs).

| Who | Ensures |
|---|---|
| `Server::boot` | `master`, with no premise (`lemma_boot_master`: no life, no turn, no datagram yet) |
| `Server::turn`, `part`, `stop` | `mastered`: `asides_few && unproved ==> master` |
| `Server::one_run`, `shell::run` | `unproved ==> master` of all it did, for a server fresh from `boot` |
| `host::served` (the process) | `mastered_by`: the same of a run whose waits are those of the call log |

The premises and their rows: docs/master-theorem.md, "What is left".

## To land a premise

1. Prove it from `accounted_by`, `run_at`, `woven` (what `lemma_accounts` has), as a lemma on `(h, cfg, y.whole())`, or with the schedule on `told_of(r, y)`.
2. Call the lemma in `assembly::lemma_accounts`, before the use, and delete the conjunct from `unproved`. If a part stays open, put the smaller predicate in its place.
3. Delete its line in docs/master-theorem.md. `lemma_unproved_boot` loses one `reveal`.

What the branches under way will change:

- Done, phase-cl-actok: `acts_left` (each act is allowed, or has what its arm names as open) stands where `acts_allowed` did, and `act_ok::lemma_lives_ok` gives `life_ok` from it and from
  `slept_well`, which `lemma_waits_fine` proves. Each row closed in `act_ok.rs` makes the premise smaller; nothing here changes.
- phase-cl-recvfix is in. `resets_answered` asks only for the datagrams of `resets_left::reset_corner` now, and `given_answered` only for the tokens of connections that were over. `packets_opened` and
  `errors_answered` did not go, as this file once expected, but ask only for the packets of `packets_left::packet_corner` now (and of `first_met::first_corner`, of the datagram that begins a connection): `all_heard_out` says of each packet that
  opens that it is an act or why not, and where its reason is the master's too the clause is proved (`packets_left::lemma_packet_heard`). The corners are the reasons that are wider: docs/areas/cl-recv.md.
- phase-cl-redteam corrected `master::able` and `due_at` (MM-101, MM-102, MM-170) and made `held_for` a conjunct of `master`; `assembly::theorem_master_led` proves that one, so `unproved` has no part of it. Row mm-held-records keeps the failed 1200-byte check.

When `unproved` is empty: delete it and `mastered`, and write `master(..)` in the ensures.

## Decisions

- **An implication in `ensures`, no `requires`.** The entry points stay callable by unverified code.
- **`mastered` is opaque.** The implication written out in the ensures took `Server::part` to 86% of the cap in dev (80% with the name); it is 54% to 72% now with its closing proofs in `lemma_part_none` and `lemma_part_end`.
- **The waits are derived, not assumed.** `lives_asleep` is needed for `moves` in any case, and speaks of every clock read. At the read that ended a wait nothing was queued and no timer was due (`settled::clocked_ok`), so its first arm holds.
- **At the process, the measurements are some.** `host::mastered_by` says "for some `x`" of `Res`: no system call shows them. `Server::turn` says it of the server's own.

## Measured

`shell` on five seeds at e818f711b: the dearest fn is `shell::idled::lemma_idled_born`, 6,932,708, which this work did not touch; a merge that adds to its context may push it over 7,000,000.
