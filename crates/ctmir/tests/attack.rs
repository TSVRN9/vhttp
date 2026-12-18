//! CTMIR-ATTACK (adversarial review of the MIR-level CT claim, 2026-12-18): the verified pipeline over
//! `data/attack.json`, the shipped-config dump of tools/ct-fixtures/attack (its src/lib.rs says how it was made),
//! with that directory's manifest.txt.
//!
//! Each `gap_*` test asserts what a sound claim would report and fails today; it is `#[ignore]`d with the gap named,
//! so gates stay green. `held` pins the classes tried that are rejected today.
use ctmir::pipeline::{pipeline, Mode};

const DUMP: &[u8] = include_bytes!("data/attack.json");
const MANIFEST: &[u8] = include_bytes!("../../../tools/ct-fixtures/attack/manifest.txt");

fn report() -> String {
    let r = pipeline(DUMP, &vec![MANIFEST.to_vec()], &Mode::Check).map_err(|e| String::from_utf8_lossy(&e).into_owned());
    String::from_utf8(r.unwrap()).unwrap()
}

fn ok(r: &str, f: &str) -> bool { r.contains(&format!("root ctattack::fx::{f} ok\n")) }

/// GAP CTMIR-A1 (leak model, D7 at the root's entry): a `ct::secret` parameter of an enum type is secret only in its
/// fields. `pub_agree` relates secret arguments by `shape_eq`, so both runs have the same variant, and a branch on the
/// variant is accepted while the `checked` line prints the parameter as secret. The shipped tree has one:
/// `quic::pn::pn_len_sel(full, largest_acked: Option<u64>)`, `#[ct::secret(full, largest_acked)]`, matches on
/// `largest_acked` (crates/quic/src/pn.rs:223) and is `ok` with `secret=full,largest_acked` (expected-labels-glue.txt).
#[test]
#[ignore = "GAP CTMIR-A1: a declared-secret enum's variant is assumed public (D7); a branch on it is accepted"]
fn gap_a1_secret_variant_branch_accepted() {
    let r = report();
    assert!(r.contains("checked ctattack::fx::atk_secret_enum secret=b "), "{r}");
    assert!(!ok(&r, "atk_secret_enum"), "a branch on a declared-secret Bit is reported CT");
    assert!(!ok(&r, "atk_secret_option"), "a branch on a declared-secret Option's variant is reported CT");
}

/// GAP CTMIR-A2 (accounting only in exec and scripts): the report's `declassify` lines are informational in
/// `report_sound` (no `line_ok` clause), and the pipeline keeps one site per (fn, file:line). Two releases on one line
/// give one `declassify` line, and ct-check.sh's "one declassify per line" grep counts `declassify(`, which
/// `declassify::<u8>(` does not match; so declassify-gate.sh accounts one TRUSTED row for two releases.
#[test]
#[ignore = "GAP CTMIR-A2: two declassify calls on one line yield one declassify site; site completeness is not proved"]
fn gap_a2_declassify_sites_merge() {
    let r = report();
    assert!(ok(&r, "atk_two_declass_one_line"), "{r}");
    let n = r.lines().filter(|l| l.starts_with("declassify ctattack::fx::atk_two_declass_one_line#")).count();
    assert_eq!(n, 2, "two declassify calls, {n} report sites:\n{r}");
}

/// Classes tried that hold today (each rejected, with the reason the review found).
#[test]
fn held() {
    let r = report();
    for f in [
        // terminal paths: panic machinery (`&Location`, `fmt::Arguments`, `!`) is outside the subset; a secret loop
        // guard is a SecretSwitch although the theorem is termination-insensitive
        "atk_if_panic", "atk_panic_fmt", "atk_unreachable", "atk_hang",
        // writable statics: a raw pointer (static mut), UnsafeCell (atomics), LocalKey::with (thread-locals)
        "atk_static_mut", "atk_atomic", "atk_tls",
        // closures and fn pointers: closure aggregates and calls through values are outside the subset
        "atk_closure_branch", "atk_closure_ok", "atk_fnptr",
        // intrinsics and std bodies with no row are unresolved
        "atk_cmp", "atk_max", "atk_unchecked", "atk_rotate", "atk_lz", "atk_u128_mul",
        // drop glue of a non-trivial value with secret fields; a parameter left undeclared
        "atk_drop", "atk_undeclared",
    ] {
        assert!(!ok(&r, f), "{f} is reported CT:\n{r}");
    }
    // an immutable static is a constant of the dump: correct to read as public
    assert!(ok(&r, "atk_static_imm"), "{r}");
}
