# The MIR side over bytes

Stages E3 and E4 of `calls.md` §2.1 (`phase-x86-tvtypes`): one MIR step of `ctmir::sem_eff_run` on terms. The simulation, the relation on memory
(`eff_abi`), the machine's side and the comparison at a cut are there, not here. An earlier version of this file planned rows of their own over
`sem_eff` with MIR's addresses equal to the machine's; both are given up: a moved argument and a result built in place share one machine address
while MIR has two live objects.

## 1. Values (`ef_val.rs`, proved)

A value is a list of chunks `Ck { n, k }`, `n` bytes each. `cks_ok(v, ns, q, cs, bs)` says that the chunks `cs` are the MIR bytes `bs`; `Vw` holds what that
is read against: `eff_abi`'s `Known`, MIR's memory, `Lie`, and the MIR object of each private object.

| Chunk | MIR's bytes |
|---|---|
| `Un` | uninitialised |
| `Int(t)`, at most 8 bytes | each uninitialised, or that byte of `t` without provenance |
| `Word(t)`, 8 bytes | `eff_abi::bytes_rep` of the machine's word `t`: an integer, or a pointer, whose MIR address is another number |
| `Own { ob, off }`, 8 bytes | if all there, a pointer `off` bytes into private object `ob`, which the machine does not have |

A chunk never claims that a byte is initialised. The code that needs it is undefined otherwise, and then nothing is claimed.

| Operation | Accepts | Refuses |
|---|---|---|
| `split(a, cs, from, k)` | a cut at any byte of `Un` and `Int` | a cut inside `Word` or `Own`: `bytes_rep` knows a pointer by the whole word |
| `overlay(a, dst, off, src, n)`: `sem_eff::over` | as `split` at both ends | |
| `number(a, cs, n)`: `dec` | `n` of 1, 2, 4, 8, any mixture of `Un` and `Int` | `Word`: the number of a pointer is its MIR address, which the machine does not have |
| `pointer(a, cs)`: `dec_pv`, by `pk_ok` | one chunk of 8 bytes, of one provenance | a pointer put together from parts |

**Integers read from seen memory.** `sem_eff_ty::norm` lets an integer be read from the bytes of a pointer and gives the pointer's MIR address, without
provenance; the machine reads its own address there, another number. The same for a pointer read from bytes of different provenances, and for 1, 2 or 4 bytes of a
pointer. Such a read is undefined under the flag `EEnv::whole`, which the simulation's environment `whole::env_w` sets: `sem_eff_ev::get` refuses a value in which a byte lost its provenance
(`stripped`). The claim of whole.rs is made without the flag; that the program has no such read is the hypothesis `whole::unstripped` of the simulation, an open row of `landing.md` §1. The other way, an invariant at every cut that the
integers a piece will read have no provenance, needs a quantifier over the elements of each `Vec`; and LLVM does not keep such reads faithful either. `ptr.addr()` and
casts of a pointer value read no memory: they stay defined, with MIR's address.

## 2. To do, in order

| Piece | File | Mirrors |
|---|---|---|
| The state (defined: `SSt`, meaning `st_ok`; `local` proved): private objects as chunks, seen ones by the machine's address (a term), activations, MIR's writes to seen objects as a log on the machine's memory at the cut, with `mem_rep` to that | `ef_state.rs` | `Cfg`, `EFr`, `Mem` |
| Places. Proved on both kinds of pointer: a move by a displacement (`moved` = `shift`), `field`, `element`, and `load_own`, a load from a private object. To do: derefs, downcasts, subslices, stores, loads from seen objects | `ef_place.rs` | `sem_eff_ev::place`, `get`, `set` |
| Typed copies: `Word` to `Int` (open, §1), padding, niches; the facts a valid value gives | `ef_norm.rs` | `sem_eff_ty::tnorm` |
| Operands and rvalues | `ef_rv.rs` | `oper`, `rval` |
| Statements | `ef_stmt.rs` | `sem_eff_run::stmts` |
| Terminators, calls pushed on the frame stack, returns, drops, calls without a body (x86-mir) | `ef_term.rs` | `sem_eff_run::term` |

Loads and stores of seen objects use `ef_mem::{thm_load, thm_store}`. `thm_load` gives `bytes_rep` at the address read: words are counted by address (`eff_abi::word_of`). Also a load of `[p, p + n)` gives E5 the fact that the machine may read there.
