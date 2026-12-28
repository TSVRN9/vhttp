# cl-x86bg: the shipped binary refines the MIR

Goal: the claims about the server's MIR hold of the instructions in the static binary, so rustc's and LLVM's code generation leave the trusted base. Crate: `crates/x86`.
The design is `docs/x86/design.md`; the simulation of functions that allocate or make system calls is `docs/x86/calls.md`; what the merge changes is `docs/x86/landing.md`;
the ledger is `docs/x86/tasks.md`. This file is the plan.

The work follows the table in `calls.md` §4, one row after the other:

| Row | State |
|---|---|
| E6, the walk over MIR and machine together | the walk and its table are proved (`ef_walk`, `ef_led`, `ef_table`); of the 849 functions 575 are accepted with the cuts that the producer proposes, 478 of them with all that they call (`tests/walk.rs`, survey g185 of 28 December, commit 43e7bfb14; where the work stopped: the end of `docs/x86/tasks.md`). Open: the rest of the functions, and the set-up of the heap (calls.md §2.4) |
| The length of a slice drops provenance (`sem_eff_ty::norm_ptr`, a ruling of the owner) | done |
| Tail jumps | done, but where the caller's result is in a hole of its frame |
| `memcpy` of a length that is not constant | done in the walk for `memcpy` (`calls.md` §3). Open: `memmove`, `memset`, and the hypothesis that no run of MIR copies a part of a pointer (`ef_haul::torn_at`) |
| `&mut [T]` callees | open |
| Arguments on the stack (42 functions) | done in the walk (`calls.md` §2.4a), for words that are only read; 5-seed runs to come |
| Cuts for the 49 loops left, and for the eff side | the eff side has a producer (`tests/walks`), which joins what the walk finds at a place; loops with memory of changing length are refused |
| `main_refines` from the table, and its gate | open; the first of its two tables is accepted on the shipped file |

Decisions:
- **What an image constant is** is a hypothesis of each MIR step (`ef_seg::knows`) and not of the symbolic state: the state would have to carry it through every write, and a check of a
  state could not see it. The simulation proves it once, where a piece begins (`ef_cut::footing`), and every piece keeps it.
- **A walk refuses**; it never guesses. The matcher that proposes substitutions and the producer of cuts are unverified, and the proved checks decide.
- **A cut says what a height, a length or a flag is, not which branch gave it.** Where two ways of a function meet, the producer names a byte as the larger of two bytes that have names, so that no order between them has to survive.
- **The walk tells itself each new comparison twice**: as the branch or MIR's block says it, and in the form that `simp` gives its term (`ef_walk::plainer`). Terms to come are in that form, and a fact is looked up by its term.
  Only comparisons: what is at a place is told by the shape of a fact, the read first, and a second one turned round misleads the matcher (tried: 42 functions more were refused).
