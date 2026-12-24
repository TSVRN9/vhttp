# cl-x86bg: the shipped binary refines the MIR

Goal: the claims about the server's MIR hold of the instructions in the static binary, so rustc's and LLVM's code generation leave the trusted base. Crate: `crates/x86`.
The design is `docs/x86/design.md`; the simulation of functions that allocate or make system calls is `docs/x86/calls.md`; what the merge changes is `docs/x86/landing.md`;
the ledger is `docs/x86/tasks.md`. This file is the plan.

The work follows the table in `calls.md` §4, one row after the other:

| Row | State |
|---|---|
| E6, the walk over MIR and machine together | under way: `Reads` has an implementation (`ef_reads`); the claims of a MIR step may use how the piece began and where the image has the constants |
| The length of a slice drops provenance (`sem_eff_ty::norm_ptr`, a ruling of the owner) | open |
| Tail jumps | open |
| `memcpy` of a length that is not constant | open |
| `&mut [T]` callees | open |
| Cuts for the 49 loops left, and for the eff side | open |
| `main_refines` from the table, and its gate | open |

Decisions:
- **What an image constant is** is a hypothesis of each MIR step (`ef_seg::knows`) and not of the symbolic state: the state would have to carry it through every write, and a check of a
  state could not see it. The simulation proves it once, where a piece begins (`ef_cut::footing`), and every piece keeps it.
- **A walk refuses**; it never guesses. The matcher that proposes substitutions and the producer of cuts are unverified, and the proved checks decide.
