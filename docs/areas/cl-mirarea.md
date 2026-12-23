# Area cl-mirarea: the verified MIR analyser

**End state.** Every fn of the shipped server is inside the MIR model or named with the reason; every fn that touches a
secret is a constant-time root; the analyser trusts the dump and the MIR model, nothing else. (The taint theorem is
cl-taintsem's, the cost relation's payments are cl-costtls's.)

## Where it stands (2026-12-22)

- Bounded roots have no undefined behaviour and always end (`guard::theorem_guarded`, `theorem_ends`).
- The model equals native on generated fns (`scripts/sem-fuzz.sh`, a sanity check): seeds 1 to 10 agree on every vector the
  translator takes, 95% or more of each.
- `Box`, `!` locals and `assume` are in the model; semconf runs box code natively and in the model with equal results.
What is offered (branch wip-mirarea-pin, the last `Ready:` line) stands so:

- 160 of the 845 budgeted fns of `expected-budget.txt` have a proved MIR cost. ct-check does not translate `core`, `alloc` and
  `vstd` bodies yet: it would show more fns whose work no tick pays than its cap of 3. cl-costmaster pays them; then the three
  `translate-crate` lines go in.
- A first look at every body of the binary's dump (17,975, on the later branch): of our own fns that are called, 32 stay outside
  the model: `crates/os`, `crates/loader` and what calls them, and two loops over a `Vec` by value in `quic::conn::rx`. Below
  them std's `Vec` of values that own memory is outside: its bodies use raw pointers.

This branch holds more, in part waiting for the owner (`mem::swap` and `Vec`'s fns are new rules of the model):

- 157 of the 784 budgeted fns of `expected-budget.txt` had a proved MIR cost at `f5f3c2f3`. Since then the model also reads calls
  that do not return, `mem::swap` (`ctmir::swap`, three assignments in place of the compiler's intrinsic), `Vec`'s read-only fns
  at any element type, and the drop of a `Vec` whose elements need none; the shipped build encodes all MIR of h3, quic and
  quictls. With `core`, `alloc` and `vstd` translated that makes 235 paid, and 94 read to the end but not paid by their ticks.
  ct-check does not translate those three yet: its cap on unpaid fns is 3. The unpaid belong to cl-costcid and cl-costmaster.
- Many of the 94 are `*t = x` where `t` was just `take`n: MIR drops the old value there, though it is always `None`. On
  phase-cl-costmaster these sites all call `byteq::drops::{refill, spent}`. Left here: write those two so that MIR has no drop in
  them (to try: `mem::swap`, then `ManuallyDrop` of a `Some` that cannot be), with no new rule in the relation.
- Who does what (agreed with cl-costmaster, 2026-12-22): it pays the unpaid fns and owns the coverage of roots and
  `expected-budget.txt`; this area owns the model, the lowering and the std rows. cl-callgraph writes `ct-front budget`, which
  the coverage report will extend.
- Next refusals, by cause: `Vec::{push, set, set_and_swap, with_capacity, from_elem}` at other element types than `u8`, whose cost
  depends on the element; the drop of a `Vec` whose elements need one (18 types, a loop over their glue); `saturating_add`;
  `vstd::unreached`; constants by reference.

## The decision on `Box`

A `Box<T>` is its contents by value (a one-field value). rustc reaches them through a raw pointer it reads from the box's
own pointer field and uses in the very next statement; `unbox::unboxed`, part of the
MIR model, writes that use as the box's field, so no pointer value exists. The core language, its theorems and the frames
stay as they are, and no heap enters them. The alternative, a heap of blocks with raw pointers, would
also let std's own `Vec` and `Box` bodies be read, but every frame lemma and both theorems would carry it. It stays the fallback
for what the value model cannot say. A pointer used later than that and any other raw pointer stay refused, and so does a body
that writes through a box while a copy of what holds one, or a borrow, may still name it (`names_ok`;
docs/rca/2026-12-22-box-two-names.md).

## Order

1. Done: UB guards on bounded roots; the fuzz.
2. std bodies translated; a std row and an instance at other generic arguments told apart; tuple constants.
3. `Box`, with recursive types (`byteq::avl::Node`).
4. A verified report naming every shipped fn as inside the model or outside it with every reason, pinned, only shrinking.
5. The std rows' semantics (cth-std-rows): fewer rows, each checked against its body where the model can read it.
6. Done: the forwarder check (`ctmir::fwd`): every fn of `crates/os` and `tools/ct-front` makes exactly the calls, with the
   arguments and the result, that `tools/ct-driver/expected-forward.txt` lists. It prints a body's whole behaviour and compares
   the text with that file, instead of holding a table of expected traces in Verus: one thing to read, and no fn can be left out.
   The claim is about runs of `sem`'s own steps; the symbolic run that prints the text is proved against them (`fwd_sym`).
   Left: ct-front's file reads and writes should rest on the premises there are, or go away (ct-front-os-forward); no premise is added.
7. tr-42's fns that still touch a secret outside a constant-time root; the guards on constant-time roots, not only bounded ones.
8. cat-C14 and mem-binary-ct as far as MIR goes; the x86 sessions take the binary.

**Scripts.** A check that a claim rests on is written and proved in Verus (owner, 2026-12-22). `ct-zarr.py` and `sem-fuzz.sh` are
diagnostics; the pinned verdicts and the coverage count of `ct-check.sh` become the verified report of item 4.
