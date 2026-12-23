# CT-ASM: a root with no symbol in the image passed as `absent` with no evidence that nothing runs it

Defect: `asm-root <path> absent` claims only that the root is `#[inline(never)]` and that the image has no symbol of
its mangled name or a clone (`pipeline::root_absent`). ct-check accepted it silently. If the symbol matching missed an
instance that ships (a dump compiled apart from the image, a renamed symbol), the root's code would ship unchecked
under an `absent` line. On the current build the five absent roots (aes128_encrypt_block, aes128_gcm_seal/open,
quic::route::ct_eq_token, quictls::keys::initial_keys) are genuinely unreachable: the server calls `_work`, `_sel` and
`initial_keys_b` instead, and ct_eq_token's one caller is itself dead; the linker drops them (`nm` shows no form of the
names; checked by a MIR walk).

Fix: the verified `ctmir::reach::reach_pipeline` (ensures `reach_report_sound`) walks the shipped build's dumps (E9's
set: os's bin and every shipped crate) from every entry fn, extern indicator and static along E9's collector edges and
same-named or same-symbol instances, and prints `reach <path> unreached` for each listed root no walk reaches. ct-check's
asm step fails if an `absent` root has no such line.

How it escaped: design CTASM-R11 reasoned that an `#[inline(never)]` root without a symbol cannot ship; it took the
symbol matching as exact and left the absence unchecked against the program.

Class: a negative verdict (nothing to check) accepted on the analyser's own failure to find its object. Catch: an
absent verdict needs independent positive evidence of absence (the reach line), else the gate fails.
