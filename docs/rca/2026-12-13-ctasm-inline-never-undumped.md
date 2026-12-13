# ct-dump never wrote `#[inline(never)]`: every CT-ASM root rejected

Defect: `ctasm::pipeline::inline_never` (B5, CTASM-R11) looks for `#[inline(never)]` in `items[].attrs`, but ct-dump
filled that list from rustc_public's `all_tool_attrs` only (`ct::`, `verus::`, `verifier::`), so the attribute could never
appear: on the shipped build all 39 roots gave `reject <path> not #[inline(never)]`, including those that carry it
(`crypto::rsa::rsa_pss_sha256_sign`, `crypto::p256::p256_ecdh`). Fail-closed (a reject, never a false `ok`/`absent`).

Fix: ct-dump appends `#[inline(never)]` to a local fn item's `items[].attrs` when rustc's `codegen_fn_attrs(..).inline` is
`InlineAttr::Never`, the answer codegen hands LLVM as `noinline` (tools/ct-driver/src/dump.rs; TRUSTED.md's ct-dump row
says so). ctmir reads that list only through `attrs_from` (ct:: attributes) and `item_ghost` (verus::internal), so its
checks do not move.

How it escaped: B5's spec named a dump field that A8's dumper task (FnAbi and mangled names) did not list, and the B5
witnesses use built `MirCrate` values, not a dump. Class: a verified stage's spec reads a dump field the trusted dumper
never writes. Catch: ct-check's asm step fails unless every manifest root is `ok` or `absent` on the real dumps, so a
field the dumper omits shows as rejects at the first run.
