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

**Open: integers read from public memory.** `sem_eff_ty::norm` lets an integer be read from the bytes of a pointer and gives the pointer's MIR address, without
provenance. The machine reads its own address there, another number (equal modulo 4096). So `Word(t)`, which is what a load from public memory gives, is not `Int(t)`
after a copy at an integer type, unless the bytes had no provenance; and no rule of the semantics says so, for any `u64` behind any reference. The same for a pointer read of bytes with different provenances: `dec_pv` gives an address of no provenance, and `byte_rep` claims nothing of parts of pointers,
so `pointer` holds for bytes of one provenance only (`one_prov`). And since a part of a pointer is claimed nothing of, loads of 1, 2 and 4 bytes are open too. Two ways out:

- *An integer read of bytes with provenance is undefined*, as one more check under a flag of `EEnv`, like those of `strict`: the claim is then about runs with the flag, and that the
  program has none that differ is the source side's to show. It fits the remedy `calls.md` already names for overlapping `&mut`. Proposed.
- *An invariant at every cut* that the 8-byte integers the piece will read have no provenance. It needs a quantifier over the elements of each `Vec` and the fields behind each pointer.

**Decided by x86-mir: the first**, as a flag `whole` of `EEnv` on typed reads; not merged here yet. It narrows what `main_refines` says: nothing about a run in which a typed read strips
provenance. That limit has to be written where the claim's other limits are, with who shows that the program has no such run. Until the merge such loads are refused.

## 2. To do, in order

| Piece | File | Mirrors |
|---|---|---|
| The state (defined: `SSt`, meaning `st_ok`; `local` proved): private objects as chunks, seen ones by the machine's address (a term), activations, MIR's writes to seen objects as a log on the machine's memory at the cut, with `mem_rep` to that | `ef_state.rs` | `Cfg`, `EFr`, `Mem` |
| Places. Proved on both kinds of pointer: a move by a displacement (`moved` = `shift`), `field`, `element`, and `load_own`, a load from a private object. To do: derefs, downcasts, subslices, stores, loads from seen objects | `ef_place.rs` | `sem_eff_ev::place`, `get`, `set` |
| Typed copies: `Word` to `Int` (open, §1), padding, niches; the facts a valid value gives | `ef_norm.rs` | `sem_eff_ty::tnorm` |
| Operands and rvalues | `ef_rv.rs` | `oper`, `rval` |
| Statements | `ef_stmt.rs` | `sem_eff_run::stmts` |
| Terminators, calls pushed on the frame stack, returns, drops, calls without a body (x86-mir) | `ef_term.rs` | `sem_eff_run::term` |

Loads and stores of seen objects use `ef_mem::{thm_load, thm_store}`. **Open:** `thm_load` gives `bytes_rep` at offsets in the object that are multiples of 8, and MIR checks
the address only; an object at an address that is no multiple of 8 has other words. x86-mir is changing `eff_abi` to count words by the address, which closes it. Also a load of `[p, p + n)` gives E5 the fact that the machine may read there.
