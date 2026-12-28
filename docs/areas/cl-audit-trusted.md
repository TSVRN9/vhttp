# cl-audit-trusted: TRUSTED.md against the guarantee

## The guarantee and what it rests on

If rustc, Verus and Z3 are correct and the seven premises hold, every line of the program runs according to its spec.
Behind that sentence stand: the seven premises, the "Trusted base" bullets, the pinned versions, the rows of the
table, and the unverified scripts of "Scripts" below.

## Removed by this audit

| Was trusted | How it went |
|---|---|
| vest_lib 0.2.2: 31 `external_body`, 3 `assume_specification`, 1 axiom, 1 external type, 1 `global size_of usize == 8` (tr-28) | dependency removed. The varint spec (`wire::varint::spec_varint`), its RFC 9000 §16 theorem and the writer are ours; the parser already was. |
| `usize` taken as 64 bits by wire, quic and h3 proofs (came with the row above; `--no-cheating` does not look into dependencies) | the proofs that used it now hold on any width Verus admits (below). |
| derived `Clone`/`Copy` rows (tls `Level`, quic types) | not trusted: Verus verifies `derive(Clone)` inside `verus!` and `derive(Copy)` makes no fn; `e9_report_sound` admits no other shipped fn outside. The rows' text was also false (quic derives `Clone, Copy` without `test-support`). |
| "a `ghost` line's fn returns unit and does nothing", for any fn a manifest names | `ctmir::policy::ghost_shape` admits one path, the fixtures' shim. |

What replaced the width assumption:

- `walk`, `walk_b`, the fragment count and the CRYPTO run count are `u64`.
- `Arena::lemma_len_fits`: a view's length fits `usize`.
- New `requires`, each met by its callers: `encode_section_c` (`fs + 2 <= usize::MAX`), `H3ServerApi::crypto_read`
  (`max <= usize::MAX`).
- `ack_deadline_of` returns `None` on a range count that would not fit.

## The list

"Kept" means nothing here could be proved away: the reason is in the row's own last cell.

| Item | State after the audit |
|---|---|
| Premises 1 to 7 | the owner's fixed list; not work of this audit |
| Base: rustc, Verus with `by (compute)`, Z3, vstd | kept |
| Base: UDP stack, clock, getrandom | kept |
| Base: `crates/os` | kept (ct-front-os-forward) |
| Base: RFC formalizations | kept: no proof reaches the English |
| Base: `Vec` lengths not capacity; one std sentence on `capacity` | kept |
| Pinned versions; test-only dependency list | match `Cargo.lock` and the pin files; vest_lib lines gone |
| Timing rows: AES/GCM/SHA/HMAC/HKDF, P-256/ECDSA, RSA | kept (below MIR) |
| CT check scope | counts match `tools/ct-driver/taint.txt` (11 public, 2 length, 5 verdict, 26 exclusions; the text said 28, fixed) |
| Secret lifetime | kept (tr-43; erasure cannot be stated) |
| CT front end: MIR dump | kept; vest_lib sentences gone |
| E9's Verus-configuration record | kept (fd6-vrun-flags) |
| `ct-front` | kept; 37 cost roots matches `cost-targets.txt` |
| CT manifest | kept; the `ghost` sentence narrowed (above) |
| CT semantics | kept |
| Compiler and CPU | kept |
| Cost model | kept; said `ct-check.sh` diffs 36 parser verdicts, it is `claim_ok` over 37 cost roots, fixed |
| Four `ct-declassify` outcome rows (gcm, p256, ecdsa) and three retry rows of `attempt` | kept: the first are proved equal to the return and listed for the gate; the retry ones are public only by probability |
| Generated specs; SHA-256, HMAC/HKDF, AES-GCM, P-256, ECDSA, RSA-PSS specs | kept: transcriptions. `ECDSA_SIGN_MAX_ATTEMPTS` is 4, as said |
| `by (compute)` results | kept (part of Verus) |
| RFC-quantity gate | kept (sc-rfcq-resolve, sc-rfcq-meaning) |
| Kernel duvet exceptions | kept (sc-cf-shell-exceptions) |
| Cost-charge gate | kept (cat-C15-semantic-cost) |
| Text gates' `main` and script | kept (9t7) |

How far "the text is true" was checked: `tools/doclint.py` finds every identifier, path and line TRUSTED.md names
(it reports nothing for TRUSTED.md); the counts, versions and pins above were compared by hand. The long prose of the
timing, CT scope, CT semantics and `Vec` bullets was not re-read sentence by sentence against the code.

## Scripts a claim rests on

Proved checkers with an unverified caller: `ct-check.sh` (ct-front row), `textgate.sh` (text gates row).
With a row or a named gap: `cost-charge.sh`, `rfc-quantity.sh` (rows), `ct-binary.sh` (compiler row),
`declassify-gate.sh` (ct-front row), `acceptance.sh` (aud-F6, cat-C5), `ask-sites.sh` (mem-ask-sites).
Without: the run of record itself (tr-run-record) and the rest (tr-scripts). TRUSTED.md may not grow, so these are
open rows in `docs/carryovers.tsv`.

## Compile-time assertions outside `verus!`

118 `const _` lines under `crates/*/src` (quic 65, h3 32, tls 10, loader 6, quictls 2, byteq 1, shell 1, os 1), about 100
of them on `size_of`, 14 `needs_drop` in tls (`ch_parser/ext.rs`, `ch_parser/field.rs`, `hs_exec.rs`). rustc checks each
one. That the number or property asserted is the one a memory or drop clause takes as its premise (`sized()`, `ask_z()`,
the parsers' "owns no heap") is read by eye: no proof links them (tr-const-asserts). The text removed with the quic
derive row counted three such items.

## Stale lines in the premise list, not edited (the list is the owner's)

- P-OS 1 says "within the length std passes": `crates/os` calls `libc` itself.
- P-OS 4 speaks of one `setsockopt` at startup: start-up makes up to seven (`shell::host`), PMTUDISC_PROBE for IPv4 and
  IPv6 and IPV6_DONTFRAG among them.
- P-OS 5 says each method's arguments are "a verified MIR-level check": it is not built (ct-front-os-forward).

## Left behind

Names of `vest_lib` in ctmir's std-model and ghost tables match nothing any more (dead branches, not removed).
`tools/rfc-quantity-allow.txt` still vouches for the two removed varint predicates (the merge's file).

## State at handover (WIP, not Ready)

Whole crates passed on seed 0 before the last edits: wire 56, h3 1734, quic 7462. quictls passed but for one lemma,
which then passed in its module. shell: its whole run had 11 errors; fixed since (module checks by `dev.sh` only):
the three width bugs (`backlog`, `holds`), the three varint facts, `UnitsG::unmatched`, `UnitsG::datagram`,
`home_end::lemma_stays_all`.

Left:
- shell over the rlimit: `home_end::lemma_anywhere_end` (and `lemma_rests_end`, order-sensitive),
  `home_ack::lemma_packet_ack`, `critic::busy::lemma_pings_are_no_progress_rejects`; then `impl_units`
  (`lemma_part_pre`, `lemma_finish`, `part`, now with their own solver) and the whole crate again.
- ct-check: passes (exit 0) after re-pinning asks, steps, wire's and quic's totals and one erased-ghost label.
- not run: seeds 1-4, `scripts/prepush.sh`, the text gates after the last shell edits.
- `tools/rfc-quantity-allow.txt` has two stale vouches (the merge's file), so `rfc-quantity.sh` is red.

Stopped at the usage limit (WIP). Next step: split `home_end::lemma_anywhere_end` (its facts before
`lemma_stays_all` are the cost: an `assume` in place of the last call still ran out), then the three other shell
proofs above, then `scripts/quick.sh` on the changed shell modules and `scripts/prepush.sh`.
