# CT-ASM statement: a declassify call released all 64 bits of `rdi`

## Defect

`sem::step` emitted `Declass(rdi)` at every call to a `<c>::ct::declassify` instance. The judge matched that by making
all of `rdi` public at the shim's entry. The shims take `u8`..`u64`, `usize`/`isize` or `bool`
(`crypto::ct::Declassifiable`). Under the psABI the bits of `rdi` above the argument are undefined, and LLVM passes
`declassify(x as u32)` in the untruncated register. So the asm claim released up to 56 bits more than the
`ct-declassify:` row vouches for. Because `parts_at_declass` drops every constraint after the first differing
`Declass`, a difference in those undefined bits also freed everything after the call.
CTASM-ATTACK reproduced it: a secret `rdi` sent to `declassify::<u32>`, then a branch on `rdi >> 32`, was accepted.

## How it escaped

The statement modelled declassification on the MIR one (`declassify(x)` releases `x`) without asking what `x` is at
the machine level. The asm event recorded a register, not a typed value, and no adversarial review compared the two.

## Class

An observation event that records a machine container (a register, a slot) where the source-level claim is about a
typed value it holds. The container carries bits the type leaves undefined.

## Catch

- `theorem::declass_arg_w` reads the instance's argument type from its v0 name (`I <path> <basic type> E`), and
  `decl_w` takes the narrowest instance at an address. `ctx_of`'s `declass` maps each shim address to that width.
- `step` emits `Declass(rdi mod 2^(8w))`. A declassify name without a known basic type is an ordinary call and
  releases nothing.
- The judge's `call_to` makes only the low `w` lanes of `rdi` public (`judge_ctl::decl_rdi`). `sound_ctl` proves it
  from `lemma_decl_lanes`: equal low `w` bytes give those lanes, and the other lanes keep their old claim.
- `tests/attack.rs::declass_releases_only_its_width` covers it.
- Class sweep: the only other event that carries a register value is `Vt`. It leaks operands at the width the
  instruction reads them (`rv(s, o, w)`), so it already holds the typed value.
