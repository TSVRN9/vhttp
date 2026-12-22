# A box copied by rustc was two values in the model

**Defect** (never merged; found by the reviewer of the `Box` model before it was offered). In `ctmir::sem` a `Box<T>` is its contents by
value. rustc's GVN and copy propagation may turn a move of a value that holds a box into a copy, and then go on through both names, which
is right in Rust's memory: both hold the same pointer. In the model a write through one name left the other with the old contents. A fn
that put a secret in a box through one name and branched on it through the other was reported `ok`
(`tools/ct-fixtures`: `neg_box_two_names_leak`).

**Why nothing stopped it.** The model's comment argued from the source language: a box is not `Copy`, so a statement that copies a whole
box can be refused and nothing else can alias it. MIR after optimization is not bound by that. The check looked at copies of a local whose
type *is* a box, not of one that *holds* a box, nor at `&` borrows into a box that outlive a write.

**Fix.** `sem::names_ok`, a conjunct of `locals_ok`, so of every lowered body: a body that writes through a box copies nothing that may
hold one, in any operand position; and a `&` to or into a box goes to the call that ends its own block and nowhere else, with no
write in between, and that callee has nowhere to keep it. A body that does not fit is `Unsupported`.

**Class.** A value model of a type that has an address: every rule that says "the borrow checker excludes this" must hold of the MIR
rustc emits after its passes, not of the source. For `&` and `&mut` the model already states that premise in TRUSTED.md; for `Box` it is
now a check instead of a premise. Closed for `Box` by that check, and by fixtures on both sides (`pos_box`, `pos_box_write`,
`neg_box_secret`, `neg_box_two_names`, `neg_box_two_names_leak`).
