//! CTMIR-ATTACK (adversarial review of the MIR-level CT claim, 2026-12-18): the verified pipeline over
//! `data/attack.json`, the shipped-config dump of tools/ct-fixtures/attack (its src/lib.rs says how it was made),
//! with that directory's manifest.txt.
//!
//! `a1_*` and `a2_*` pin the two gaps the review found, closed by COORD-CT92; `held` pins the classes tried that were
//! rejected already.
use ctmir::pipeline::{pipeline, Mode};

const DUMP: &[u8] = include_bytes!("data/attack.json");
const MANIFEST: &[u8] = include_bytes!("../../../tools/ct-fixtures/attack/manifest.txt");

fn report() -> String {
    let r = pipeline(DUMP, &vec![MANIFEST.to_vec()], &Mode::Check).map_err(|e| String::from_utf8_lossy(&e).into_owned());
    String::from_utf8(r.unwrap()).unwrap()
}

fn ok(r: &str, f: &str) -> bool { r.contains(&format!("root ctattack::fx::{f} ok\n")) }

/// CTMIR-A1 (docs/rca/2026-12-18-ct-secret-shape-public.md): `pub_agree` relates secret arguments by `shape_eq`
/// (D7), so a declared-secret parameter whose type has an enum of two or more variants would have its variant taken as
/// public. The policy now rejects such a `ct::secret` unless `ct::secret_shape_public` names the parameter too, and the
/// `checked` line then prints it as `shape=`.
#[test]
fn a1_secret_variant_needs_shape_public() {
    let r = report();
    assert!(!ok(&r, "atk_secret_enum"), "a declared-secret Bit is reported CT:\n{r}");
    assert!(!ok(&r, "atk_secret_option"), "a declared-secret Option is reported CT:\n{r}");
    let rej = r.lines().filter(|l| l.contains("secret_shape_public")).count();
    assert!(rej >= 2, "no shape rejection:\n{r}");
    assert!(ok(&r, "atk_secret_option_marked"), "{r}");
    assert!(r.contains("checked ctattack::fx::atk_secret_option_marked secret=o shape=o ret="), "{r}");
}

/// CTMIR-A2 (docs/rca/2026-12-18-ct-declassify-sites.md): `report_sound` states that every declassify call site a root
/// reaches has a `declassify <path> bb<k>` line, once; sites are MIR blocks, so two calls on one source line are two.
#[test]
fn a2_two_declassify_on_one_line() {
    let r = report();
    assert!(ok(&r, "atk_two_declass_one_line"), "{r}");
    let n = r.lines().filter(|l| l.starts_with("declassify ctattack::fx::atk_two_declass_one_line bb")).count();
    assert_eq!(n, 2, "two declassify calls, {n} report sites:\n{r}");
    let s = r.lines().filter(|l| l.starts_with("site ctattack::fx::atk_two_declass_one_line bb")).count();
    assert_eq!(s, 2, "two declassify calls, {s} site lines:\n{r}");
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
