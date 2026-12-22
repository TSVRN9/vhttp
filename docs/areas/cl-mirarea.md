# Area cl-mirarea: the verified MIR analyser

**End state.** Every fn of the shipped server is inside the MIR model or named with the reason; every fn that touches a
secret is a constant-time root; the analyser trusts the dump and the MIR model, nothing else. (The taint theorem is
cl-taintsem's, the cost relation's payments are cl-costtls's.)

## Where it stands (2026-12-22, dumps of feda5da5)

- Bounded roots have no undefined behaviour and always end (`guard::theorem_guarded`, `theorem_ends`).
- The model never differed from native on generated fns (`scripts/sem-fuzz.sh`, a sanity check), but on seeds 3 and 6 the
  translator took fewer than the 3 of 4 vectors the script wants, so the fuzz is not offered yet. Tuple constants, the main
  refusal there, are read since.
- `Box` is in the model; semconf runs box code natively and in the model with equal results.
- Of the 746 budgeted fns of `expected-budget.txt`, 85 have a proved MIR cost. The others are refused at the first thing the
  translator cannot read. With `core`, `alloc` and `vstd` bodies translated (they are in the dump already), 93 have one, and the first refusals of the other 653 are:

| Fns | First refusal | Cause |
|-----|---------------|-------|
| 462 | a local type outside the subset | `Option<Box<..>>` in `H3Conn`'s, `Streams`' and `Connection`'s tables |
| 41 | the same | raw pointers inside `Vec::deref`, `Vec::index`, `mem::swap` |
| 56 | ambiguous key | a std row and a translated instance share a path at other generic arguments |
| 21 | unresolved | `h3::frame::put_varint_c`, called from quic: h3's MIR is not encoded in the shipped build |
| 17 | a type outside the subset | a raw pointer, `dyn` or `!` met while translating a type |
| 46 | constants, signatures, glue | tuple and by-reference constants; `&mut` in a signature's struct; glue of one `&mut` |
| 10 | singles, and `UnpaidCycle` (7) | cl-costtls pays the cycles |

Only a fn's first refusal is reported, so these counts are a lower bound on the work, not a forecast.

## The decision on `Box`

A `Box<T>` is its contents by value (a one-field value). rustc reaches them through a raw pointer it reads from the box's
own pointer field and uses in the very next statement (all 1,572 uses in the shipped dumps); `unbox::unboxed`, part of the
MIR model, writes that use as the box's field, so no pointer value exists. The core language, its theorems and the frames
stay as they are, and no heap enters them. The alternative, a heap of blocks with raw pointers, would
also let std's own `Vec` and `Box` bodies be read, but every frame lemma and both theorems would carry it. It stays the fallback
for what the value model cannot say. A pointer used later than that, a
copied box and any other raw pointer stay refused.

## Order

1. UB guards on bounded roots; the fuzz.
2. std bodies translated; a std row and an instance at other generic arguments told apart; tuple constants.
3. `Box`, with recursive types (`byteq::avl::Node`).
4. A verified report naming every shipped fn as inside the model or outside it with every reason, pinned, only shrinking.
5. The std rows' semantics (cth-std-rows, cth-cframe): fewer rows, each checked against its body where the model can read it.
6. Done: the forwarder check (`ctmir::fwd`): every fn of `crates/os` and `tools/ct-front` makes exactly the calls, with the
   arguments and the result, that `tools/ct-driver/expected-forward.txt` lists. It prints a body's whole behaviour and compares
   the text with that file, instead of holding a table of expected traces in Verus: one thing to read, and no fn can be left out.
   Left: a premise for what std's file calls do for ct-front (ct-front-os-forward).
7. tr-42's fns that still touch a secret outside a constant-time root; the guards on constant-time roots, not only bounded ones.
8. cat-C14 and mem-binary-ct as far as MIR goes; the x86 sessions take the binary.

**Scripts.** A check that a claim rests on is written and proved in Verus (owner, 2026-12-22). `ct-zarr.py` and `sem-fuzz.sh` are
diagnostics; the pinned verdicts and the coverage count of `ct-check.sh` become the verified report of item 4.
