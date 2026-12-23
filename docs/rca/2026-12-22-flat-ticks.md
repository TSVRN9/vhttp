# Steps charged in one sum, away from where they are made (2026-12-22)

- **Defect**: a budgeted fn ticked one amount before a loop, or before a call into a loop that took no Budget, and the loop's
  rounds ticked nothing. The bound "ticks <= x" then holds of the amount the author wrote down, whatever the loop does:
  `EvictedCids::is_gone` paid one tick for a scan of the evicted CIDs (fixed in batch 14, 9a13b005), `EvictedCids::prune`
  and `TlsTp::find` still did it, and `authority_covered` paid 0x4000 and called `Names::covers` without the Budget.
- **Escape**: Verus proves the ticks against the bound, and `decreases` proves that the loop ends; nothing in either says that a
  round has a tick. That is `cost_rel_mir`'s half (MIR steps at most `k1 * ticks + k0`), and it answers `none .. Unresolved`
  or `Unsupported` for most budgeted fns (a std body, a `Box`). A fn listed so was pinned, reviewed for its verdict, and its
  ticks were read by nobody: the refusal of an unpaid loop and the refusal of an unknown construct had one line between them.
- **Class**: cost claims that are promises. The variant: the check that would refuse is precise, so it gives up on the whole
  body for a construct that has nothing to do with the loops.
- **Fix**: every loop of a budgeted fn ticks on each round, and a callee that loops takes the Budget, contracts unchanged.
  tls's key schedule returns its work as a ghost count, asserted against the tick, as the other crypto entries did.
- **Peers**: quiche, quinn and ngtcp2 have no such claim to compare with.
- **Catch**: `ctmir::cost_ctl`, proved (`ct-front ctl`, the cost stage of `scripts/ct-check.sh`): over the shipped binary's MIR, from
  what the program calls on the server each turn, steps <= 30000 * ticks + K0. A loop, a recursion or a callee whose steps no
  tick pays is refused by name in every body reached, whether or not it takes the Budget and whatever its `cost_rel_mir` verdict.
  A first check, `paid_loops`, read each budgeted fn alone and needed a policy file of excused callees; `cost_ctl` needs
  no such file and reads every body the turn, a connection's end, the stop and `Server::boot` reach, so it is gone. What it read
  and `cost_ctl` does not: budgeted fns that none of these reach (start-up before `boot`: carryover sc-boot-outside).
- **Evidence**: `tools/ct-fixtures/rel/ct_rel_flat`: `flat_*` fns whose contracts hold in Verus and which must be refused, by name
  (`expected-flat.txt`), beside the `paid_*` ones, which must not. The first run over the shipped dumps named the known sites and
  the rest of the sweep's list.

## Second half: drops and library work

The first version of the check stopped at a `Drop` and at a library fn, so the same defect could sit there. It did:

- `CapVec::new` zero-fills its slots. Its budgeted callers outside quic ticked the fill beside the call, by hand; nothing would
  have refused one that did not. A free of a tree, of a list of buffers or of a stream's state was charged the same way.
- quic's sweep found amounts below the work: `poll_stream_events` was charged 85,120 for up to 612 events at 8,326 (about
  5.1 million); `stream_stop_sending` had no tick for its lookup and descents (5,589); the peek at a key phase unmasked the
  header a second time (36,290 and the packet's length) unpaid; connection IDs were compared at 1 an entry; frame lengths
  were measured by serializing the frame.

**Catch**: `ctmir::cost_ctl` follows drop glue as any other body, so a free of many things is refused unless it is made on the
Budget. A first check, `paid_drops`, excused library fns and drop glue by policy lines, and one of those hid a leak
(2026-12-22-owned-slots-leak.md); it is gone with them. In the source, a fill ticks itself (`CapVec::with_slots_b`,
`ByteQueue::with_slots_b`), and a slot known to be empty is written by `byteq::drops::refill`, whose requires says so.

## Third half: the check's own rows (review, 2026-12-23)

- A `root` line that named nothing in the dump was passed over: rename `Server::part` and the check went on without it. Now each
  must name an instance (`cost_ctl::roots_ok`, proved).
- Start-up's rows had four `open` drops, each said to be of an emptied list. One was not: a certificate without a name was refused
  after the configuration was built, and the drop freed its certificates unpaid and its key unwiped. An `open` row excuses the
  glue wherever it is reached, so nothing could tell. Now `byteq::drops::emptied`, whose contract takes only an empty list, is the
  one place where such a drop is let be; the assignment into the caller's slot goes by `refill`, and there is no `open` row left.
  Class: 2026-12-22-owned-slots-leak.md's, an exception that names a place and not its reason. The fix is the same: the reason is a
  `requires`, and the row names the fn that has it.
- `expected-flat.txt` names bodies, and three fixtures shared one: each `flat_*` root is now also run alone, and must be refused.

## What it does not say

- Library work of a length: a fill, a copy or a reallocation inside the standard library is one step of the model, held by the
  `open` rows of `tools/ct-driver/cost-rows.txt` (carryover cat-C15-semantic-cost). `paid_drops` did name these in budgeted fns;
  until the rows are gone, only the source's own ticks pay them (fixture `flat_fill` is not refused).
- That a `Vec::push` stays within its buffer: vstd models no capacity (TRUSTED.md, `Cost model`). `CapVec` proves it by its `cap`.
- Unwinding is not followed: a panic aborts.
