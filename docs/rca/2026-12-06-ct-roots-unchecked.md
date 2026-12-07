# ct-check.sh failed on phase-sc: crypto::siphash's CT roots and quic's `sat_ConnApi` were never run through it (phase sc; found by F-CT)

Status: fixed on phase-sc-fct. The catch that found it is scripts/ct-check.sh, which verify.sh runs: it fails closed on
each of the four defects below, so nothing reached main. C4.

- **Defect**: F-QR added `root crypto::siphash::siphash24_16` and `root crypto::siphash::token_key` to
  `tools/ct-driver/manifest.txt`. ct-check.sh could not pass with them:
  - `add64_exec` calls `u64::wrapping_add`. The std model (`ctmir::sem::std_model`, exec twin `look.rs`) had rows only for
    `u32::wrapping_add` and `u64::wrapping_sub`, so both roots were rejected as `Unresolved`.
  - `le64_exec` named `s` secret and left its offset `o` unnamed. A root's callee must name every non-ghost param, so
    both roots were rejected (`Attr`).
  - No selftest vector covered either root, so the coverage step would have failed.
  - Their `checked` lines were not pinned in `tools/ct-driver/expected-labels.txt`.
- **Second defect, same escape**: `quic::api::conn::sat_ConnApi` (the ConnApi witness, c904b65 and earlier) is
  `#[cfg(verus_keep_ghost)]`, so the shipped build compiles it and its MIR is dumped. Its doc claimed that no build
  ships it. Its two `[u8; 0]` locals are unit-like array sites, and ct-zarr.py fails the shipped quic dump on them. The
  fix uses empty `Vec`s' slices and corrects the doc.
- **Escape**: in the sc wave, only F-CT runs ct-check.sh (briefs: the integrator runs it on the merged tree). The other
  tasks' gates were Verus and the cheap gates, and none of them reads the CT manifest or the shipped dumps.
- **Class**: C4, a gate that a change depends on but does not run: an input of ct-check.sh (a manifest root, a dumped
  body) changed and was never checked.
- **Catch**: ct-check.sh, in verify.sh. Every one of the defects above fails it: the reject lines, the coverage join
  (`cover`) and the label diff (`ct-report.sh`). Since F-CT, the glue runs (tls, quictls, quic) fail the same way. The
  fix adds the `u64::wrapping_add` row (spec and exec twin, checked by Verus, and a `call_not_std` length fact in
  `sem_sanity.rs`), `#[ct::public(o)]` on `le64_exec`, two vectors checked against the compiled fns
  (`crates/crypto/tests/siphash.rs`), and the re-pinned labels and steps.
- **Evidence**: before the fix, `ct-front check` of the shipped crypto dump printed `reject crypto::siphash::siphash24_16
  Unresolved .. calls core::num::<impl u64>::wrapping_add`, and then, once that row existed, `reject .. Attr
  crypto::siphash::le64_exec: parameter o (#2) not named`. After the fix it prints 14 of 14 roots ok. `ct-zarr: .. mir-quic.json holds a unit-like array site`, at
  `quic::api::conn::sat_ConnApi` locals 3 and 27, went with the `Vec` fix.
