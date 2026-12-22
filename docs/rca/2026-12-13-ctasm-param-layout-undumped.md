# CT-ASM seed: reference parameters whose pointee had no layout row were "outside design 7"

Defect: `ct-front asm=` rejected crypto::sha256::sha256_block (`&mut [u32; 8], &[u8; 64]`) and
loader::load::pkcs8::pkcs8_fill (`&Lay8, &[u8]`) with `seed: a parameter type outside design 7`, though a reference to
a sized type is design §7's `RefSized`. `seed_core::param_kind` sizes the pointee with `layout_size`, which reads the
dump's `layouts` rows, and ct-dump wrote a layout only for constants' types and the types they hold: `[u8; 64]` and
`Lay8` appeared in no constant, so `param_kind` was `None`.

Fix: ct-dump (`Dump::instance`) queues the pointee of every reference parameter of every dumped body for `layouts`
(not `dyn` or fn-pointer pointees, which `layouts` never takes). No spec changed; the seed now sees the pointee size.

How it escaped: A9's seed tests used fixture crates whose root parameters were slices and integers; `&[T; N]` and
`&Struct` parameters first met the seed on the shipped build.

Class: an analyser input the dumper fills only as a side effect of another walk. Catch: the dumper's layout rows for
parameters are now driven by the parameters themselves; the asm step's `seed:` reject names the gap whenever a root's
pointee still lacks a row (a reject, never an accept).
