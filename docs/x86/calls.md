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

## 2. The decision: rows over `sem_eff`

A `fn_refines` row speaks of `Val`s, in which an owner of heap memory has no address, so it cannot be stated for about three quarters of the
functions, whatever the checker learns. `main_refines` is stated over `ctmir::sem_eff_run::eff_run`, whose `Mem` has objects of bytes, raw pointers,
allocation and system calls. So the functions below `rt_start` get rows over `eff_run`, of one kind, and `fn_refines` rows stay for the leaf
functions that have a leakage clause (crypto).

Rejected: `Vec` and `Box` as special `Val`s in `repr` (each container of `alloc` would be trusted instead of run, and `main_refines` would still need a
bridge); inlining everything into one row for `rt_start` (no composition, and 850 functions in one certificate).

**The claim of an eff row.** The entry: a `Mem` related to the machine's state, that is, for each live object the bytes known (`By`) are the machine's at its
address, mapped, writable if the object is, and apart from the callee's stack, the image and the allocator's records; the arguments as bytes in registers.
The conclusion: address choices exist such that in every environment that makes them the MIR run returns with related memory and result, the
exchanges are equal, and every byte that is neither public, own nor the allocator's is as before. A run that exits, panics or stops for fuel gives prefixes of the
exchanges; undefined behaviour gives nothing, which is where the checker's facts come from.

**What carries over** from `tv`: terms and rules, every step file, the image's constants, case splits, the write log and its reads (`tv_log`), certificates,
the induction over the table. **New**: the MIR side over `Mem`; regions found by permission facts instead of by signature; the frame lemma, that a
callee's run under a deeper frame stack is its own run; the entry and exit relations.

## 3. The order

| Step | State |
|---|---|
| CALL to a row, direct and through the GOT | done: aggregate results, result areas, exclusive regions that are the caller's or its slots |
| Jump tables, constants of the image | done |
| `&mut` parameters: entry, writes in MIR, stores and read-modify-write of regions, the return | done for shapes with fixed offsets; a store at an index only bounded is refused |
| A caller of a row with `&mut` parameters | open: `tv_callee::plain` refuses it. The slots after the call are new variables, as the result area's bytes are |
| `mem`'s routines at a constant length, as a step (`mem_step`'s rows) | open |
| Tail jumps: a JMP to a row's address with the stack as at entry | open |
| Eff rows: the relation, the MIR side, the frame lemma, leaves (`rt_call.rs`'s contracts of the allocator, `sys6`, exit) | open: the next large piece |
| The producer of cuts for loops, unverified | open |
| `main_refines` from the table; `rt_start` loops for ever, so prefixes (`cl-x86-live`) | open |
