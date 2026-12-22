# Control flow and calls: the plan of the area

The goal: every CALL, tail call, jump table and loop of the shipped `.text` taken by the checker `tv` for all functions, and the accepted functions
composed into `whole::main_refines`. The checker itself is `design.md` §8. The measure is the census, `tests/tv_survey.rs` over the static executable.

## 1. The census (static executable, 851 function symbols)

| Functions | Refused at |
|---|---|
| 645 | the signature: `abi_val::repr` gives it no meaning in registers and memory |
| 106 | the MIR side: a statement, or a callee without a MIR body or a signature |
| 54 | a loop: nobody proposes its cuts |
| 14 | (accepted with everything they call) |
| 11 | no MIR body of that name |
| 21 | the return, a callee without a row, or one instruction |

`&mut` parameters alone moved 6 functions out of the first row and accepted none. By their MIR locals, of 840 functions 358 have a raw pointer, `Box` or `Vec` in
the signature, 226 more have one in a local only, and 233 have none nor call a function that does (a number too high: generic callees count as plain).
Calls with `&mut` arguments are taken since; they moved no function by themselves, because their callers stop elsewhere first.

The 106, by the first thing that gives up:

| Functions | Refused at |
|---|---|
| 35 | nothing to do: the MIR never returns (`unreached`, the panic paths of `core` and `alloc`), so no `fn_refines` row says anything of them; the eff side shows they are not reached |
| 23 | `Transmute` (constructors of `Vec`, `CapVec`, `ByteQueue`; `Vec` in a local) |
| 18 | the cap on terms or fuel: a tree of paths, not a sum |
| 14 | a leaf function without a rule (`mem`'s routines, slices to arrays) |
| 10 | a callee that is marked, or has no MIR body |
| 6 | `==` on something that is no int, a read at an index of an array of aggregates |

## 2. The decision: rows over `sem_eff`

A `fn_refines` row speaks of `Val`s, in which an owner of heap memory has no address, so it cannot be stated for about three quarters of the
functions, whatever the checker learns. `main_refines` is stated over `ctmir::sem_eff_run::eff_run`, whose `Mem` has objects of bytes, raw pointers,
allocation and system calls. So everything below `rt_start` is checked over that semantics, and `fn_refines` rows stay for the leaf
functions that have a leakage clause (crypto).

Rejected: `Vec` and `Box` as special `Val`s in `repr` (each container of `alloc` would be trusted instead of run, and `main_refines` would still need a
bridge); inlining everything into one row for `rt_start` (no composition, and 850 functions in one certificate).

### 2.1 One simulation, no claim per function

`rt_start` serves for ever, so claims of the form "if the MIR call completes, the machine returns" cannot be put together into `main_refines`. The eff side is
therefore one simulation of whole configurations: a relation between `sem_eff::Cfg` and `MState`, and for each cut a finite piece of
both runs that leads from related states to related states. Function entries, returns from calls and loop heads are cuts alike. A call pushes a
suspended activation, a return pops one; a callee's run is never looked at under another stack, so no frame lemma is needed. Cuts are checked one by one, and
the theorem is an induction over the pieces.

**Where objects lie.** `Places` maps the shape of memory to an address, and every new object lengthens that shape, so a placement is a list of addresses by object
number, made along the run, and beside it the answers to `mmap` (`ef_sim::Ch`; `Er::Env` must be shown never to happen: `room`). **A placement is not where the
machine has the object.** LLVM merges equal constants, keeps one copy for two locals, builds a result where the caller wants it. So the relation gives each live public
object a machine place of its own (`eff_abi::Lie::at`), and its MIR address only needs room: a heap block's is computed from its place in the
allocator, every other object lies below (that both have room: `ef_room.rs`): a global or a
local has 2^32 addresses to itself, the locals of all activations numbered through, so a call, a return and a loop that makes a local anew find
their places by counting (`ef_frame::laid`). A local that LLVM keeps in registers or removes is *private*: it has a MIR address and no
machine place, and its bytes are terms.

**Stack and address space.** Each suspended activation has a bound on what its callees take of both, a function of its arguments (`need`), because 102
functions of the image recurse; at a call the callee's bound and the frame fit in the caller's.

**The relation on memory.** One direction only: a MIR byte `By(b, _)` of a public object is the machine's byte at the object's machine place; `Un` says nothing. So
typed copies, padding and `MaybeUninit` need no cases. Of what is left of a pointer that was overwritten in part it claims nothing, so a write need not show that it cuts none. Live objects do not overlap, so what a load gives depends on the address, not on the
provenance; the provenance matters only for whether MIR goes on. Public bytes and arguments never carry the provenance of a private object, which is why
code that follows an address it was given cannot reach one.

**Permissions are facts.** Where MIR loads `n` bytes at `p` without undefined behaviour, `[p, p + n)` is in a live object, hence mapped for the machine: a fact
of the path, `Can(n, writable, p)`, and the machine's accesses are checked against such facts as they are against regions now.

**After a panic** the machine may only report it and exit (`ef_sim::dies`, as `whole::dying` asks): the piece that ends in one shows it, once, of the panic handler.

**Risks, known.** (1) `main_refines` runs with `strict: false`, under which two `&mut` that overlap are no undefined behaviour, but LLVM assumes they do not. Where it
reorders accesses on that ground the piece is refused; the remedy is the claim under `strict: true`. (2) A pointer cast to an integer, or compared with another, shows its MIR address, which is not the machine's: `eff_abi` keeps the two equal modulo 4096, and any other use is refused.

**What carries over** from `tv`: terms and rules, every step file, the image's constants, case splits, the write log and its reads (`tv_log`). **New**: the simulation theorem,
the memory relation, the MIR side over bytes, permission facts, the comparison of both write logs at a cut.

| Stage | Files (`crates/x86/src`) | State |
|---|---|---|
| E0 the start: from every entry `_start` makes the MIR body begins, with a place for each global and local (4096 bytes to choose from, so also the machine's address modulo 4096); `check_begin` runs on the dump | `ef_begin.rs` (`theorem_begin`) | proved; what is left to give is `stepped` |
| E1 the simulation theorem: local steps give `main_refines` | `ef_run.rs`, `ef_sim.rs` (`theorem_main`) | proved |
| E2 the relation on memory; load, store, new object, death of an object keep it | `eff_abi.rs`, `ef_mem.rs`, `ef_wrote.rs` | proved: `thm_load`, `thm_store`, `thm_local`, `thm_see`, `thm_private`, `thm_frame`, `thm_kill_all`; E3 to E6 are to call them |
| E3 the MIR side: bytes as terms; places, operands, rvalues, statements | `ef_val.rs`, `ef_state.rs`, `ef_place.rs`, `ef_rv.rs`, .. | x86-tvtypes; values are proved (`bytes.md`) |
| E4 terminators: calls unfolded in place, returns, intrinsics, drops | `ef_frame.rs`, `ef_term.rs` | proved, on memory: a call that MIR may make puts the callee's activation on the stack, its locals private and in free stretches (`thm_call`); a return (`thm_ret`); `StorageLive`, `StorageDead` (`thm_live`, `thm_dead`); all else keeps the layout (`thm_laid`), which the start has (`ef_begin::thm_first_laid`). Open: the same on terms (`ef_term.rs`), after E3's state |
| E5 permission facts in the machine's steps | `tv_mem.rs`, `tv_step_rg.rs`, `tv_step_wr.rs` | x86-tvcall |
| E6 a piece from cut to cut, both logs compared, calls and returns between machine frames | `ef_seg.rs` | x86-tvcall |
| E7 leaves: the allocator, `sys6`, exit (`rt_call.rs`) | `ef_leaf.rs`, `ef_sys.rs` | x86-tvdiv, with the cuts. Proved: a request granted, refused, a block given back (`thm_alloc`, `thm_refused`, `thm_free`); any writes to seen objects (`ef_wrote::thm_wrote`); every system call that returns (`ef_sys::thm_sys`, `thm_mmap`), if bytes sent are no part of a pointer and no buffer cuts one. Open: `realloc` and `alloc_zeroed`, whose code in the image has no row; the pieces of `ef_sim` made from these |

## 3. The order

| Step | State |
|---|---|
| CALL to a row, direct and through the GOT | done: aggregate results, result areas, exclusive regions that are the caller's or its slots |
| Jump tables, constants of the image | done |
| `&mut` parameters: entry, writes in MIR, stores and read-modify-write of regions, the return | done for shapes with fixed offsets; a store at an index only bounded is refused |
| A caller of a row with `&mut` parameters | done (`tv_back`), for pointees of a size the shape gives; `&mut [T]` is refused |
| `mem`'s routines at a constant length, as a step (`mem_step`'s rows) | open |
| Tail jumps: a JMP to a row's address with the stack as at entry | open |
| Eff rows, stages E1 to E7 above | begun |
| The producer of cuts for loops, unverified | open |
| `main_refines` from the table | with E1 |
