# A gate that said it finds a growing `Vec`, and could not (2026-12-25, cl-mem0)

- **Defect**: `scripts/ask-sites.sh` said that in a fn whose ensures speaks of the bytes asked, a push that may make a `Vec` grow needs
  its report. It never named one. The script settles a call by its name, and `v.push(x)` on a bare `Vec` has the name of
  `CapVec::push`, a workspace fn that asks for nothing. Row mem-ask-sites was closed on that text.
- **What it let through**: nothing we know of. A scan of the 300 fns with such a clause found 22 pushes on a name that is also a bare
  `Vec`'s in its file, and each of the 22 is on a `CapVec`. The scan is by name too, so it is a finding and no proof.
- **Escape**: the script's demos had a push only in a throwaway crate with no `CapVec`, where the name is nobody's and the rule worked.
- **Class**: C4 (a gate that passes what it says it refuses), and C1 for the row.
- **Catch**: the verified `crates/textgate` (`asks.rs`, in `gate_ok`): each place in a shipped crate's src/, outside byteq, that makes a
  buffer or a box, or pushes on a name that the file declares a bare `Vec`, has a line in tools/textgate-pins.txt, and there are at
  most `MAX_ASKS` (634). A new one fails until its line is reviewed, and past the cap it cannot be added at all. The script's text
  no longer speaks of pushes. It is no proof obligation because Verus cannot see an allocation, and vstd says nothing of a
  `Vec`'s capacity; that std does not grow a `Vec` below it would be a new premise. The way out of the list is `byteq::room`
  and `CapVec`, whose push requires room.
- **What the token rule misses** (listed at the head of `asks.rs`) is caught since cl-peak by `ctmir::asks`, proved, on the MIR of the shipped build:
  every fn that reaches the allocator is a line of tools/ct-driver/expected-asks.txt.
- **Still open** (row mem-ask-sites): that each of those places has its report, and of the right size. For a buffer made by `copy_in` or
  `box_in` it is proved: they take the Budget's `Room` for its bytes.
- **Evidence**: demos "textgate: memory asked for past byteq" and "one place more than MAX_ASKS" in gate-demos.sh.
  On this branch's first merge of phase-srv-int the cap refused a `slice_to_vec` that had come into quic's `conn/rx.rs`.
