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
| `Nil(t)`, 8 bytes | a pointer's address as a number, or a number: no byte has provenance, and if all are there the number is 0 just where `t` is |
| `Any`, 8 bytes | anything: a pointer that the machine does not have, which only a copy may move |

A chunk never claims that a byte is initialised. The code that needs it is undefined otherwise, and then nothing is claimed.

| Operation | Accepts | Refuses |
|---|---|---|
| `split(a, cs, from, k)` | a cut at any byte of `Un` and `Int` | a cut inside `Word` or `Own`: `bytes_rep` knows a pointer by the whole word |
| `overlay(a, dst, off, src, n)`: `sem_eff::over` | as `split` at both ends | |
| `number(a, cs, n)`: `dec` | `n` of 1, 2, 4, 8, any mixture of `Un` and `Int` | `Word`: the number of a pointer is its MIR address, which the machine does not have |
| `pointer(a, cs)`: `dec_pv`, by `pk_ok` | one chunk of 8 bytes, of one provenance | a pointer put together from parts |

**Integers read from seen memory.** `sem_eff_ty::norm` lets an integer be read from the bytes of a pointer and gives the pointer's MIR address, without
provenance; the machine reads its own address there, another number. The same for a pointer read from bytes of different provenances, and for 1, 2 or 4 bytes of a
pointer. So the number is a choice of the placement, as the address is: with `EEnv::num`, which `whole::env_of` sets, a typed read (`sem_eff_ev::get`) that strips bytes of
their provenance (`stripped`) takes the numbers `num(mem, p)` for them. The checker chooses the machine's bytes: it puts them under the key `(mem, p)` in the piece's
`ef_sim::Ch::nu`, for each read from seen memory. **An integer read from seen memory is then the machine's in every case**, whole or in part a pointer or not: no refusal,
no invariant about provenance, and no hypothesis for the reader. What the relation at a cut must say: the numbers already settled for the present memory are the machine's bytes
there (`Ch` only grows, so a key read by two pieces needs one answer). So the checker gives for a key all the machine's bytes from `p` to the end of its object, not only
those read: two reads at `p` can have different lengths.

- A pointer read has bytes of one provenance, or gives a pointer without provenance whose address is the machine's word: the case `one_prov` excludes needs no premise then.
- An enum's tag read from the bytes of a pointer is still undefined, if with the chosen number the variant has other pointers than with the address (`shown`).
- `Discriminant` reads the tag without a typed read. It is undefined for a tag that has provenance, unless the layout says the tag is a pointer and it is one whole pointer
  (`sem_eff_ev::clean`, checked by `clean_at` and by the interpreter): of a part of a pointer the machine has another number.
- A niche over a pointer (`Option<&T>`) asks only whether the word is 0. So `ptr_rep` says of every pointer, to dead objects too, that the machine's word is 0 exactly if MIR's address is.
  It stays so because no object is at 0 or goes round the end of the address space (`ef_place::seats`, from `mem_rep` by `lemma_seats`; every step of `ef_term` keeps it).
- `ptr.addr()` and casts of a pointer value read no memory: they give MIR's address. Refuse all but its value modulo 4096.

Two ways not taken: such a read undefined under a flag, which left `main_refines` silent about the server from the first one on unless a check excludes them; and an invariant at
every cut that integers in memory have no provenance, which needs a quantifier over the elements of each `Vec`.

**Proved** (`ctmir::sem_eff_kept`, `ef_load`): a typed copy keeps each byte, forgets it or takes its provenance, for every type; so what `get` reads from a seen object is `bytes_rep` of the
machine's bytes there (`thm_read`), if the numbers chosen for the read are those bytes (`shows`). No case per type.

## 2. To do, in order

| Piece | File | Mirrors |
|---|---|---|
| The state (defined: `SSt`, meaning `st_ok`; `local` proved): private objects as chunks, seen ones by the machine's address (a term), activations, MIR's writes to seen objects as a log on the machine's memory at the cut, with `mem_rep` to that | `ef_state.rs` | `Cfg`, `EFr`, `Mem` |
| Places. Proved on both kinds of pointer: a move by a displacement (`moved` = `shift`), `field`, `element`. To do: derefs, downcasts, subslices | `ef_place.rs` | `sem_eff_ev::place` |
| `get`, proved for every type on both kinds of object. Seen: `read_seen`, under a permission `Can`, chunks by `tv_log::log_read`; refused: size 0, and a type that may hold a pointer with an alignment below 8. Private: `read_own`, at a constant offset (a part of a chunk that may be a pointer: `ef_part`, at a type that holds none); refused: a pointer to a private object where the type may take its provenance (`ctmir::sem_eff_whole8`). Which types hold no pointer: `ctmir::sem_eff_noptr`; their words become `Int`. The numbers must be the machine's bytes (`shows`), or those of the `Word` chunks where a pointer is (`shows_own`). They are choices of the placement (`Ch::nu`): for the present memory `ef_seg::told` keeps those settled at seen objects and read-only globals, `told_own` those at private ones; a change of memory settles none for the new one. `twins`: all copies of a read-only global have the same bytes, since MIR has one number for a pointer there whichever copy the machine reads; the check of the image has to show it. `ef_settle` settles one and keeps the relation; `ef_take::take` puts it together: from a pair of the relation and a place on terms, one result under every environment that agrees with the choices. It asks for `means`: no read at the type is `Unsup`; `ef_means::readable` makes the table of such types from ranks that `x_nd` checks (`ctmir::sem_eff_means`). `ef_path::place_x` gives a whole place (`ef_site::place_goes`): the projections that read nothing are in `ef_proj`, deref and index by a local in `ef_path`. Open: an index, constant index or subslice behind a slice whose length was loaded as a word is refused, as `norm_ptr` leaves the length its provenance and MIR's number may then differ from the machine's word (`sem_eff_bare8` can say it once the model strips it, and has no user yet); operands (`oper_x`: a place then `take`, constants, `RuntimeChecks`); the facts a valid value gives | `ef_load.rs`, `ef_own.rs`, `ef_told.rs`, `ef_settle.rs`, `ef_take.rs`, `ef_means.rs`, `ef_proj.rs`, `ef_path.rs` | `sem_eff_ev::get` |
| `set`, proved from every `mir_ok` to `mir_ok` on both kinds of object. Private: `ef_put::put` (x86-tvdiv), at a constant offset; refused: a write that cuts a pointer. Seen: `write_seen`, one entry of the log for each chunk; refused: a pointer to a private object (it must be seen first), `Word` off a multiple of 8, numbers of 3, 5, 6 or 7 bytes | `ef_put.rs`, `ef_store.rs` | `sem_eff_ev::set` |
| Rvalues of values are proved: operators, casts and pointer coercions (`ef_rv.rs`), aggregates with their tag (`ef_agg.rs`), references, raw addresses, lengths and discriminants from a place and its tag (`ef_rvp.rs`). Each says `done`: the chunks are the bytes that the semantics gives, or it is undefined there. Refused: numbers over 64 bits, floats, an address as a number, `Transmute`, `ReifyFnPointer`, unsizing to a trait object, places. `ef_rval.rs` makes of them the claim about a step (`rval_goes`) for the rvalues of operands. To do: operands, the claim for the rvalues of a place | `ef_rv.rs`, `ef_agg.rs`, `ef_rvp.rs` | `rbin`, `rchecked`, `runary`, `rcast`, `ragg`, `rref`, `rdiscr` |
| Statements | `ef_stmt.rs` | `sem_eff_run::stmts` |
| Terminators: calls, returns, storage, jumps, callees, drops are proved, over values that come as chunks (`calls.md`, E4). So are switches and asserts, from the operand's number. To do with E3: intrinsics | `ef_term.rs`, `ef_callee.rs`, `ef_branch.rs` | `sem_eff_run::term` |

Loads and stores of seen objects use `ef_mem::{thm_load, thm_store}`. `thm_load` gives `bytes_rep` at the address read: words are counted by address (`eff_abi::word_of`). Also a load of `[p, p + n)` gives E5 the fact that the machine may read there.
