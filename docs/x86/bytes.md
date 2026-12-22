# Rows over byte memory

Plan of the data area (`phase-x86-tvtypes`). It covers functions that `fn_refines` cannot speak of: `Box`, `Vec`, raw pointers, `&mut` to any type,
drops, results and copies in memory. In the static executable these are nearly all functions, as LLVM inlines the small pure ones (design §8.1).
**State: this plan.** The one row over bytes that is stated is `rt_start`'s, `whole::main_refines`: its placement of objects (`whole::Places`) is chosen after the
machine's run, as §2 asks. It is an open hypothesis, and no checker for it exists.

## 1. Why not `sem`

`ctmir::sem` runs on value trees (`ctcore::sem::Val`), which have no heap and no address, and `exit_rel` forbids a write to what an argument only
leads to. Adding a heap to `Val` would be a second semantics to trust. `ctmir::sem_eff` is already trusted, gives every function reached from `rt_start` a
meaning, and its memory is bytes in objects. A value of any type is there the bytes of its layout, so **no type is refused for its shape**.

The `fn_refines` rows stay for the pure and the constant-time functions: only they have a leakage claim. A byte row has none, as its trace
holds addresses the allocator chose.

## 2. Decisions

**MIR's addresses are the machine's.** `sem_eff` leaves every address to its environment. We choose it: a global has its image address, a heap block the
allocator's answer, a local that LLVM keeps in memory its place in the frame, and any other local a place in `[2^47, 2^63)`, which no user address meets. A
pointer is then the same word on both sides. The alternative, a relation between two address spaces (CompCert's injections), would put a renaming into
every load, comparison and cast, and a pointer cast to an integer would have no relation at all.

**The environment follows the run.** Those choices are known only as the machine runs, so a row says: *there are* addresses such that the runs agree. Each step
of the MIR run gets its own environment. Objects are only appended and exchanges only added, so no two steps ask the same question, and one
lemma joins the steps' environments into one `EEnv`. Rows then compose at a CALL by joining runs. Globals and functions have one address throughout.
`whole::same_io` has this form for the whole run; a row for a callee needs it for entry, exit and memory too.

**One relation between memories** (`brel`): each initialised byte of each live object that is not a local held in registers is the machine's byte at the same
address, mapped, and writable if the object is; objects meet neither the image's code nor the stack below the frame nor each other. Uninitialised MIR bytes may be
anything. Bytes of no object are unchanged but for the allocator's own and those below `rsp`.

**Undefined behaviour claims nothing**, and that is what makes accesses safe: a load MIR makes is of a live object, so it is mapped on the machine.

**No type-based or `noalias` rule is assumed.** Two pointers with provenance in different objects do not meet; two into one object meet unless their
offsets say otherwise. LLVM also uses `noalias` on `&mut` arguments. Where a function needs it, the row can be stated on runs with
`EEnv::strict`, whose `Uk::Alias` is that rule, and the row's user then owes a run without it. Rows say which they are.

## 3. Pieces, in order

| | Piece | Files | Depends on |
|---|---|---|---|
| 1 | `brel`, entry and exit of a callee's row on `sem_eff::Mem` and `EV` | `tvb_rel.rs` | |
| 2 | Joining the steps' environments; a call's run as a piece of its caller's (`sem_eff` never looks at the frames below, but at the return) | `tvb_env.rs`, `tvb_run.rs` | 1 |
| 3 | `whole::main_refines` from `rt_start`'s row and the rows of all it calls | `whole.rs` | 2 |
| 4 | Symbolic bytes: an object as a list of (offset, length, term), a pointer as (object, term); load, store, copy, over the arena of `tv_term` | `tvb_mem.rs` | |
| 5 | The symbolic step of `sem_eff`: places, operands, rvalues, statements, terminators; one function per spec function, as `sem_eff_x*` has them | `tvb_ev.rs`, `tvb_step.rs` | 4 |
| 6 | The machine side: `sym_step` as it is, regions of the form "the bytes of object `k`" beside `Rg`'s | `tv_step_rg.rs`, `tv_step_wr.rs` | 4 |
| 7 | The segment check: both logs brought to disjoint writes and compared at cuts, CALLs and returns | `tvb_seg.rs` | 5, 6 |
| 8 | CALL to a byte row, to the allocator's symbols and `mem`'s routines (contracts proved in `alloc*`, `mem_*`), and the SYSCALL wrapper | `tvb_call.rs` | 7 |
| 9 | The producer of cuts, for loops and for the places of locals; nothing it says is trusted | outside the proofs | 7 |

Order of functions once 7 stands: drop glue first (most symbols, no loops but for slices, one pointer in), then `&mut` to structs, then results in memory.

## 4. Known difficulties

- LLVM moves, merges and drops stores, so between two cuts the memories differ. Only ends of segments are compared.
- MIR allocates all locals of a frame at `enter`, and a symbol holds the inlined bodies of 16 others on average, so a segment has hundreds of small objects. Most
  never have their address taken; they need no address term.
- A read of a byte written through another pointer needs the two apart. Provenance gives that for different objects only.
- `__rust_alloc` may fail in MIR's environment; the machine's allocator calls `rt_exit` or returns null. The environment must be told the same answer.
