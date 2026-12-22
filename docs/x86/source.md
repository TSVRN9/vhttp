# The source side: from a Verus contract to the MIR semantics

Area plan (phase-x86-mir). `mir.md` has the semantics, `design.md` the machine side. This file says what joins Verus to MIR, what of it is
trusted, and what is open. Kept true: a row changes in the commit that changes the fact.

| Piece | State |
|---|---|
| One semantics: `sem` (constant time, pure `tv` rows) and `sem_eff` (all of the program) agree on `sem`'s subset | proved (`theorem_agrees`, `thm_agrees_plain`) |
| Every function the static server reaches has a meaning | measured by a verified checker: 14348 of 14348 (`mir.md` §8) |
| Every symbol of the executable has its MIR body | measured: 853 symbols, `scripts/static-build.sh dump`; 9 are assembly with proved contracts, 3 are the allocator's shims |
| The premise that joins Verus to MIR, as one predicate | `ctmir::contract::meets` |
| From that premise to `sem`'s runs, and to the machine code of a row | `ctmir::contract_sem`, `x86::contract` |
| std's functions that vstd gives a contract: the contract against their body in the dump | 46 functions; tested (§3), not proved |
| `eff_refines`: the addresses of `MirEnv` tied to the machine's, entry and exit with `Box`, `Vec` and raw pointers | open, with the `abi` area |

## 1. The premise

Verus proves a function against its contract in its own logic; rustc compiles the same source to MIR. That the two mean the same program is
trusted, and was a sentence of prose ("rustc and Verus are correct"). It is now a predicate, `contract::meets(m, i, f)`:

> For every function `f` that Verus verifies and its instance `i` in the dump, if the functions `f` uses by a trusted contract meet theirs,
> every run of `i`'s body from arguments that satisfy `f`'s `requires` avoids undefined behaviour and panics, and if it returns, `f`'s `ensures` holds.

`f.requires` and `f.ensures` are Verus's own, not a copy: a changed contract changes the predicate. How a value of a Verus type lies in memory
is the trait `Repr`, whose instances are part of the statement.

**What the predicate leaves out, because Verus does not promise it.** Each would make the premise false.

- *Memory.* vstd's contracts of `Vec` and `Box` say nothing of a failed allocation. So the environment never fails one, a run that finds no
  address is no counterexample, and neither is a panic that `alloc` raises for a capacity past `isize::MAX` (`no_memory`).
- *Aliasing.* The bytes a `&mut` argument reaches meet those of no other argument (`Args::apart`) nor its own pointee, and a reference is one
  that safe code can hold (`fresh`): not a `&` to bytes written since. Safe callers give no others.
- *Ghost values.* Memory does not determine what a `&mut Ghost<T>` or a `&mut` inside a `&mut` ends with. So `returned` says that there are
  `final` values, borne out by memory, of which `ensures` holds; for integers and references to them that is one value.
- *The gaps of our semantics.* A run that ends in `Unsup` claims nothing here. `sem_eff_ok::closed` excludes it.
- *Termination.* A run that has not ended claims nothing. Verus proves termination, but `shell::run` is exempt.
- *Type invariants.* Verus assumes a `type_invariant` of its arguments and does not put it in `requires`: a `Repr` of such a type must have it.

**The strict checks** (`EEnv::strict`, `mir.md` §2) are in the premise only for bodies of `sem`'s subset: there all code is safe Rust, and the
borrow checker is what rules a breach out. For std's `unsafe` code only the tests speak (`scripts/eff-check.sh` runs all with them).

## 2. What follows from it

- `contract_sem::thm_contract_sem`: where `sem` completes a call that meets `requires`, its result and slots are the bytes of a return of
  which `ensures` holds. From the premise (strict), `theorem_agrees` and `thm_eff_run_ok`; the environment may still lack an address, which
  `ample` rules out (`thm_honours`).
- `x86::contract::thm_contract`: with a row's `fn_refines`, the machine code returns that same result, making no system call.

- `x86::contract_int::thm_word`: for a function from an integer to a `u64` or `usize`, called from the program's first memory, `rax` at the
  return is a number that `ensures` allows. Nothing of the two MIR memories is left in the statement but the environment.

The first two take `same_call`: the values in `sem`, in `sem_eff`'s memory and in Verus are of one call. No row is instantiated yet.

## 3. The standard library's contracts

The premise speaks of `f` if the functions it uses by a trusted contract meet theirs. In the static executable these are few: outside panics,
the program's own code calls **46 functions of `core` and `alloc` by name** (`scripts/x86-mir.sh` counts them and writes
`target/x86-mir/subset.txt.std`, with their instances). Most calls are of `Vec`, `Option`, `Box` and indexing. `core::fmt::Arguments::from_str` is only for panic messages.
A drop, and what these functions call themselves, are not in the count.

vstd's contract of each is an `assume_specification`. Their bodies are in the dump and in `sem_eff`'s subset, so each contract is a
statement of the form `meets`, to be proved and not trusted. None is proved yet. `tools/ct-fixtures/eff/src/contracts.rs` asserts them on small inputs, and
`scripts/eff-check.sh` runs those assertions natively and in `sem_eff`, `strict` too. It leaves out `ptr::write`, `as_ptr`, `as_mut_ptr` and
`Drop::drop`, whose contracts speak of permissions or say nothing, and `box_assume_init_into_vec_unsafe`, which `vec![a, b]` reaches.
