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
| `pointer(a, cs)`: `dec_pv`, by `pk_ok` | one chunk of 8 bytes | a pointer put together from parts |

**Open: integers read from public memory.** `sem_eff_ty::norm` lets an integer be read from the bytes of a pointer and gives the pointer's MIR address, without
provenance. The machine reads its own address there, another number (equal modulo 4096). So `Word(t)`, which is what a load from public memory gives, is not `Int(t)`
after a copy at an integer type, unless the bytes had no provenance; and no rule of the semantics says so, for any `u64` behind any reference. Loads of 1, 2 and 4 bytes are free of
this: `bytes_rep` has no part of a pointer. Two ways out:

- *An integer read of bytes with provenance is undefined*, as one more check under a flag of `EEnv`, like those of `strict`: the claim is then about runs with the flag, and that the
  program has none that differ is the source side's to show. It fits the remedy `calls.md` already names for overlapping `&mut`. Proposed.
- *An invariant at every cut* that the 8-byte integers the piece will read have no provenance. It needs a quantifier over the elements of each `Vec` and the fields behind each pointer.

The first changes `sem_eff.rs`, which is trusted and not this stage's to change; it is for x86-mir and x86-lead to decide. Until then an 8-byte integer from public memory is refused.

## 2. To do, in order

| Piece | File | Mirrors |
|---|---|---|
| The state: private objects as chunks, public ones by the machine's address (a term), frames, MIR's writes to public memory as a log `Wr` on the memory at the cut | `ef_state.rs` | `Cfg`, `EFr`, `Mem` |
| Places: locals, fields, downcasts, derefs, indices; load and store on both kinds of object | `ef_place.rs` | `sem_eff_ev::place`, `get`, `set` |
| Typed copies: `Word` to `Int` (open, §1), padding, niches; the facts a valid value gives | `ef_norm.rs` | `sem_eff_ty::tnorm` |
| Operands and rvalues | `ef_rv.rs` | `oper`, `rval` |
| Statements and terminators, calls pushed on the frame stack, returns, drops, calls without a body | `ef_term.rs` | `sem_eff_run::step` |

Loads and stores of public objects need E2's lemmas on `mem_rep` (`ef_mem*.rs`, x86-mir); a load of `[p, p + n)` gives E5 the fact that the machine may read there.
