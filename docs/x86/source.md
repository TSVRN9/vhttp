# The source side: from a Verus contract to the MIR semantics

Area plan (phase-x86-mir). `mir.md` has the semantics, `design.md` the machine side. This file says what joins Verus to MIR, what of it is
trusted, and what is open. Kept true: a row changes in the commit that changes the fact.

| Piece | State |
|---|---|
| One semantics: `sem` (constant time, pure `tv` rows) and `sem_eff` (all of the program) agree on `sem`'s subset | proved (`theorem_agrees`, `thm_agrees_plain`) |
| Every function the static server reaches has a meaning | measured by a verified checker: 14351 of 14351 (`mir.md` §8) |
| Every symbol of the executable has its MIR body | measured: 853 symbols, `scripts/static-build.sh dump`; 9 are assembly with proved contracts, 3 are the allocator's shims |
| The premise that joins Verus to MIR, as one predicate | `ctmir::contract::meets` |
| From that premise to `sem`'s runs, and to the machine code of a row | `ctmir::contract_sem`, `x86::contract`; one shipped function has it with no other premise (§2) |
| std's functions that vstd gives a contract: the contract against their body in the dump | 46 functions; tested (§3), not proved |
| Functions with effects, on `sem_eff::Mem`, with `Box`, `Vec` and raw pointers | one simulation of the whole program (`calls.md` §2.1): its theorem and its start are proved, the checker of its pieces is not written |

## 1. The premise

Verus proves a function against its contract in its own logic; rustc compiles the same source to MIR. That the two mean the same program is
trusted, and was a sentence of prose ("rustc and Verus are correct"). It is now a predicate, `contract::meets(m, i, f)`:

> For every function `f` that Verus verifies and its instance `i` in the dump, if the functions `f` uses by a trusted contract meet theirs,
> `meets(m, i, f, false)`: every run of `i`'s body from a call that satisfies `requires` avoids undefined behaviour and panics, and if it
> returns, `ensures` holds. If `i` and all it calls are in `sem`'s subset, also `meets(m, i, f, true)`.

The two conditions in that sentence are not in the predicate. They say when it may be assumed.

`f.requires` and `f.ensures` are Verus's own, not a copy: a changed contract changes the predicate. How a value of a Verus type lies in memory
is the trait `Repr`, whose instances are part of the statement.

**What the predicate leaves out, because Verus does not promise it.** Each would make the premise false.

- *Memory exhausted.* vstd's contracts of `Vec` and `Box` say nothing of a failed allocation. So the environment never fails one, a run that finds no
  address is no counterexample, and neither is a panic that `alloc` raises for a capacity past `isize::MAX` (`no_memory`).
- *Aliasing.* The bytes a `&mut` argument reaches meet those of no other argument (`Args::apart`) nor its own pointee, and a `&` is not to bytes
  written since it was made (`fresh`).
- *Memory no program makes.* Live objects lie apart (`spread`), and no static that can be written is among what the arguments reach
  (`off_statics`). Under `strict` no pointer in memory may carry a record of the enum it was projected through (`bare`): that leaves out the call `f(x)` in
  `if let Some(x) = &mut o { f(x) }`, which the plain form covers.
- *Ghost values.* Memory does not determine what a `&mut Ghost<T>` or a `&mut` inside a `&mut`, a `Box` or a `Vec` ends with. So `returned` says that there are
  `final` values, borne out by memory, of which `ensures` holds. For a `&mut` to integers that is one value.
- *A returned `&mut`.* `final` of the argument is what memory has at the return. A caller that writes through the result learns nothing here of
  what the argument ends with: that takes a claim about the caller's later writes.
- *Statics that changed.* `call_ok` has the globals as the program starts with them, so after the first write to a static the predicate
  is silent. In the static executable the only one is the allocator's records, which
  no contract speaks of.
- *Runs in which a pointer's bytes show other numbers* (`EEnv::num`, `landing.md` §1). `mem_ok` asks for none, and `sem` has none. The claim about the executable is of runs with them, so
  a step from `meets` to it must first show that the function reads no such number, or extend the premise. No such step exists yet.
- *The gaps of our semantics.* A run that ends in `Unsup` claims nothing here. `sem_eff_ok::closed` excludes it. A dump with a global that
  points to a `TypeId` or a foreign static is left out (`globs_read`).
- *Termination.* A run that has not ended claims nothing. Verus proves termination, but `shell::run` is exempt. For the program, which does not end, the
  premise is `x86::whole_ask::asks`: each step's system call is one the wrapper's `requires` allows (`landing.md` §2).
- *Type invariants.* Verus assumes a `type_invariant` of its arguments and does not put it in `requires`: a `Repr` of such a type must have it.

**The strict checks** (`EEnv::strict`, `mir.md` §2) are assumed only for bodies of `sem`'s subset: there all code is safe Rust, and the
borrow checker is what rules a breach out. For std's `unsafe` code only the tests speak (`scripts/eff-check.sh` runs all with them).

`Repr` has instances for integers, `bool`, `()`, `Ghost`, references, slices, arrays, pairs and triples, `Option`, `Result`, `Box` and `Vec`
(`contract.rs`, `contract_repr.rs`). A struct of the program needs one of its own; none has it yet.

A reviewer who tried to refute an earlier form of the predicate found seven calls that made it false, three of them with a proof. All are
excluded now, each by a clause above.

## 2. What follows from it

- `contract_sem::thm_contract_sem`: where `sem` completes a call that meets `requires`, its result and slots are the bytes of a return of
  which `ensures` holds. From the premise (strict), `theorem_agrees` and `thm_eff_run_ok`; the environment may still lack an address, which
  `ample` rules out (`thm_honours`).
- `x86::contract::thm_contract`: with a row's `fn_refines`, the machine code returns that same result, making no system call.

- `x86::contract_int::thm_word`: for a function from an integer to a `u64` or `usize`, called from the program's first memory, `rax` at the
  return is a number that `ensures` allows (`word_kept`). It is for every call that `entry` places and `requires` admits, if MIR completes it.
- `rt::row_contract::varint_len_kept` is that for `wire::varint::varint_len` as shipped: **one premise, `meets`**. All else is checked on the dump
  and the executable by verified code, and `crates/rt/tests/row_contract.rs` runs it on them (`TV_STATIC`; skipped without). A changed bit of the code is refused.

The first two take `same_call`: the values in `sem`, in `sem_eff`'s memory and in Verus are of one call. The last two do not: an integer has one form in each.

**What is checked and not assumed** (`ctmir::sem_eff_ready::x_ready`, with the witness that `sem_eff_search` finds and nothing rests on):

| Fact | Why it is needed | Checker |
|---|---|---|
| the function and all it calls are in both subsets (`both`) | `theorem_agrees` | `sem_eff_okx`, `sem_eff_plain` |
| sizes and offsets of its types; the dump's constants are not writable | the same | `sem_eff_lay` |
| a run never lacks an address (`ample`) | a run that finds none claims nothing | ranks bound the depth of calls, so no recursion (`sem_eff_room`) |
| an environment exists that keeps its contract, with the dump's globals | else the claim is empty | `sem_eff_ready::thm_env` builds it |

**Left open here**: that MIR completes is a hypothesis of `word_kept`. Termination is not the difficulty (without loops and recursion, ranks bound
the run); `sem::Out::Panic` is: it stands for a panic and for a value of the wrong shape, and agreement speaks only of runs that `sem` completes. What
is missing is progress: where `sem_eff` goes on, `sem` does. That would also discharge the sentence of `sem.rs` that typed MIR never meets such a value,
which is trusted now. Functions with pointers have no such instance.

## 3. The standard library's contracts

The premise speaks of `f` if the functions it uses by a trusted contract meet theirs. In the static executable these are few: outside panics,
the program's own code calls **46 functions of `core` and `alloc` by name** (`scripts/x86-mir.sh` counts them and writes
`target/x86-mir/subset.txt.std`, with their instances). Most calls are of `Vec`, `Option`, `Box` and indexing. `core::fmt::Arguments::from_str` is only for panic messages.
A drop, and what these functions call themselves, are not in the count.

vstd's contract of each is an `assume_specification`. Their bodies are in the dump and in `sem_eff`'s subset, so each contract is a
statement of the form `meets`, to be proved and not trusted. None is proved yet. `tools/ct-fixtures/eff/src/contracts.rs` asserts them on small inputs, and
`scripts/eff-check.sh` runs those assertions natively and in `sem_eff`, `strict` too. It leaves out `ptr::write`,
`as_ptr`, `as_mut_ptr` and `Drop::drop`, whose contracts speak of permissions or say nothing.
