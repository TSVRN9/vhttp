//! The manifest parser, the labels (`decl_exec`, as `decl_spec`), the bound text and the
//! pipeline's report: the old driver's `manifest.rs`, `translate.rs` `labels` and `main.rs`
//! `poly_text` tests, ported to the verified implementations.
use ctcore::cost::{Atom, Mono, Poly};
use ctcore::IntTy;
use ctmir::lower::Reject;
use ctmir::pipeline::{at_drop, dedupe, names_crate, one_checked, pipeline, remap, Mode};
use ctmir::policy::{decl_exec, decl_shape_exec, parse_manifests, Policy};
use ctmir::text::poly_text;

const TINY: &[u8] = include_bytes!("data/tiny.json");
const ATTACK: &[u8] = include_bytes!("data/attack.json");
const MUTS: &[u8] = include_bytes!("data/muts.json");

fn v(x: &str) -> Vec<u8> { x.as_bytes().to_vec() }

fn vs(xs: &[&str]) -> Vec<Vec<u8>> { xs.iter().map(|x| v(x)).collect() }

fn s(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

fn p(texts: &[&str]) -> Result<Policy, String> { parse_manifests(&vs(texts)).map_err(|e| s(&e)) }

fn err(text: &str) -> String {
    match p(&[text]) {
        Ok(_) => panic!("accepted: {text}"),
        Err(e) => e,
    }
}

// ------------------------------------------------------------------ manifest.rs

#[test]
fn parses_every_kind() {
    let m = p(&["# header\n\
                 root crypto::aes::aes128_encrypt_block   # trailing comment\n\
                 cost-root <a::B as a::C>::parse   # predicted: bounded\n\
                 root std::array::<impl [u8; 16]>::as_slice\n\
                 declassify crypto::ct::declassify\n\
                 ghost vest_lib::prelude::Ghost::assume_new_fallback\n\
                 ghost ct_fixtures::ct::ghost_fallback\n\
                 label foo::bar secret(a,b) public(c)\n\
                 label foo::baz public()\n\
                 translate-crate vstd\n\
                 internal-crate wire\n\
                 \n"])
    .unwrap();
    assert_eq!(m.roots, vs(&["crypto::aes::aes128_encrypt_block", "std::array::<impl [u8; 16]>::as_slice"]));
    assert_eq!(m.cost_roots, vs(&["<a::B as a::C>::parse"]));
    assert_eq!(m.declassify, vs(&["crypto::ct::declassify"]));
    assert_eq!(m.ghost_unit, vs(&["vest_lib::prelude::Ghost::assume_new_fallback", "ct_fixtures::ct::ghost_fallback"]));
    assert_eq!(m.labels.len(), 2);
    assert_eq!(m.labels[0], (v("foo::bar"), vs(&["a", "b"]), vs(&["c"])));
    assert_eq!(m.labels[1], (v("foo::baz"), vec![], vec![]));
    assert_eq!(m.translate_crates, vs(&["vstd"]));
    assert_eq!(m.internal_crates, vs(&["wire"]));
}

#[test]
fn hash_inside_a_token_is_not_a_comment() {
    assert_eq!(p(&["root crypto::f::{closure#0}\n"]).unwrap().roots, vs(&["crypto::f::{closure#0}"]));
}

#[test]
fn errors_name_manifest_and_line() {
    for (text, what) in [
        ("\nexclude crypto::x\n", "unknown kind"),
        ("\nroot\n", "malformed"),
        ("\ncost-root\n", "malformed"),
        ("\ncost-root crypto::a\ncost-root crypto::a\n", "duplicate"),
        ("\nintr std::vec::Vec::push VecPush\n", "obsolete"),
        ("\nintr crypto::ct::declassify Declassify\n", "obsolete"),
        ("\nlabel foo::bar\n", "malformed"),
        ("\nlabel foo::bar secret(a b)\n", "malformed"),
        ("\nlabel foo::bar secret(a,,b)\n", "malformed"),
        ("\nlabel foo::bar secret(a) secret(b)\n", "malformed"),
        ("\nlabel secret(a)\n", "malformed"),
        ("\nlabel foo::bar secret(a,a)\n", "malformed"),
        ("\nlabel foo::bar secret(a) public(a)\n", "malformed"),
        ("\nlabel foo::bar secret(a-b)\n", "malformed"),
        ("\nlabel a::b secret(x)\nlabel a::b public(y)\n", "duplicate"),
        ("\ntranslate-crate\n", "malformed"),
        ("\ntranslate-crate a b\n", "malformed"),
        ("\ninternal-crate\n", "malformed"),
        ("\ndeclassify\n", "malformed"),
        ("\ndeclassify crypto::ct::declassify_all\n", "declassify names only"),
        ("\ndeclassify std::convert::identity\n", "declassify names only"),
        ("\ndeclassify crypto::x::ct::declassify\n", "declassify names only"),
        ("\ndeclassify crypto::ct::declassify\ndeclassify crypto::ct::declassify\n", "duplicate"),
        ("\nghost\n", "malformed"),
        ("\nghost a::f\n", "ghost names only"),
        ("\nghost vstd::prelude::Ghost::assume_new_fallback\n", "ghost names only"),
        ("\nghost crypto::ct::ghost_fallback\n", "ghost names only"),
        ("\nghost ct_fixtures::ct::ghost_fallback\nghost ct_fixtures::ct::ghost_fallback\n", "duplicate"),
        ("\nroot crypto::a\nroot crypto::a\n", "duplicate"),
    ] {
        let e = err(text);
        let line = text.lines().count();
        assert!(e.starts_with(&format!("manifest 1:{line}: ")), "{e}");
        assert!(e.contains(what), "{e} (wanted {what})");
    }
}

#[test]
fn manifests_merge_in_order_and_errors_name_the_manifest() {
    let m = p(&["root x::f\n", "root x::g\n"]).unwrap();
    assert_eq!(m.roots, vs(&["x::f", "x::g"]));
    let e = p(&["root x::f\n", "root x::g\nbogus\n"]).err().unwrap();
    assert!(e.starts_with("manifest 2:2: "), "{e}");
    assert!(p(&["root x::f\n", "root x::f\n"]).err().unwrap().starts_with("manifest 2:1: duplicate"));
}

#[test]
fn crlf_and_tabs_are_whitespace() {
    assert_eq!(p(&["root\tx::f\r\ncost-root  x::g \r\n"]).unwrap().roots, vs(&["x::f"]));
}

// ------------------------------------------------------------------ translate.rs `labels`

fn l(attrs: &[&str], names: &[&str], ghost: &[bool]) -> Result<Option<Vec<bool>>, String> {
    decl_exec(&vs(attrs), &vs(names), &ghost.to_vec()).map_err(|e| s(&e))
}

#[test]
fn labels_by_name_not_position() {
    let r = l(&["#[ct::secret(k)]", "#[ct::public(p)]"], &["p", "k"], &[false, false]);
    assert_eq!(r, Ok(Some(vec![false, true])));
    assert_eq!(l(&["#[ct::secret(a, b)]"], &["a", "b"], &[false, false]), Ok(Some(vec![true, true])));
    assert_eq!(l(&[], &["a"], &[false]), Ok(None));
}

#[test]
fn secret_shape_public_is_secret_with_its_own_mark() {
    let r = decl_shape_exec(&vs(&["#[ct::secret_shape_public(o)]", "#[ct::secret(k)]", "#[ct::public(p)]"]), &vs(&["k", "o", "p"]),
        &vec![false, false, false]);
    assert_eq!(r, Ok(Some((vec![true, true, false], vec![false, true, false]))));
    assert!(l(&["#[ct::secret_shape_public(o)]", "#[ct::public(o)]"], &["o"], &[false]).unwrap_err().contains("named twice"));
}

#[test]
fn bare_public_and_ghost_params() {
    assert_eq!(l(&["#[ct::public]"], &["a", "", "b"], &[false, true, false]), Ok(Some(vec![false, false, false])));
    // a ghost param need not (and may not) be named
    assert_eq!(l(&["#[ct::secret(k)]"], &["k", "g"], &[false, true]), Ok(Some(vec![true, false])));
    assert!(l(&["#[ct::secret(k, g)]"], &["k", "g"], &[false, true]).unwrap_err().contains("parameter g is ghost"));
}

#[test]
fn label_errors() {
    let two = [false, false];
    for (attrs, what) in [
        (&["#[ct::secret(z)]"][..], "unknown parameter name z"),
        (&["#[ct::secret(a)]"][..], "parameter b (#2) not named"),
        (&["#[ct::secret(a)]", "#[ct::public(a, b)]"][..], "named twice"),
        (&["#[ct::secret(a, a)]", "#[ct::public(b)]"][..], "named twice"),
        (&["#[ct::public]", "#[ct::secret(a)]"][..], "named twice"),
        (&["#[ct::secrett(a, b)]"][..], "unknown attribute ct::secrett"),
        (&["#[ct::secret]", "#[ct::public(a, b)]"][..], "needs a parameter list"),
        (&["#[ct::secret(a, b"][..], "malformed"),
    ] {
        let e = l(attrs, &["a", "b"], &two).unwrap_err();
        assert!(e.contains(what), "{attrs:?}: {e} (wanted {what})");
    }
}

// ------------------------------------------------------------------ main.rs `poly_text`

#[test]
fn poly_text_names_parameters() {
    let val = |x| Atom::Val(x, IntTy::Usize);
    let mono = |coef, atoms| Mono { coef, atoms };
    let gap = Atom::Gap(Box::new(Atom::Len(1)), Box::new(val(2)));
    let poly = Poly {
        monos: vec![
            mono(1, vec![Atom::Len(1)]),
            mono(13, vec![val(2), gap]),
            mono(0, vec![val(2)]),
            mono(3, vec![val(3)]),
            mono(2, vec![val(9), val(0)]),
            mono(7, vec![]),
        ],
    };
    let names = vs(&["s", "n", ""]);
    assert_eq!(s(&poly_text(&poly, &names)), "len(s) + 13*n*sat(len(s) - n) + 3*#3 + 2*_9*_0 + 7");
    assert_eq!(s(&poly_text(&Poly { monos: vec![] }, &names)), "0");
}

// ------------------------------------------------------------------ the pipeline's report

/// `tiny.json` with `tiny::tiny`'s attributes set to `attrs` (a JSON array body).
fn tiny_with(attrs: &str) -> Vec<u8> {
    let t = std::str::from_utf8(TINY).unwrap();
    let from = "{\"def\":0,\"name\":\"tiny::tiny\",\"inst\":0,\"attrs\":[]}";
    assert_eq!(t.matches(from).count(), 1);
    t.replacen(from, &format!("{{\"def\":0,\"name\":\"tiny::tiny\",\"inst\":0,\"attrs\":[{attrs}]}}"), 1).into_bytes()
}

fn run(dump: &[u8], ms: &[&str], mode: Mode) -> Result<String, String> { pipeline(dump, &vs(ms), &mode).map(|r| s(&r)).map_err(|e| s(&e)) }

#[test]
fn check_report() {
    let d = tiny_with("\"#[ct::secret(a)]\",\"#[ct::public(i)]\"");
    let r = run(&d, &["root tiny::tiny\nroot other::f\n"], Mode::Check).unwrap();
    assert!(r.contains("root tiny::tiny ok\n") && r.contains("checked tiny::tiny secret=a ret="), "{r}");
    assert!(r.split_inclusive('\n').all(|l| l.ends_with('\n')));
    let lines: Vec<&str> = r.lines().collect();
    let sorted = { let mut s = lines.clone(); s.sort(); s.dedup(); s };
    assert_eq!(lines, sorted);
    // a root without a ct:: attribute, and an unknown parameter name
    let r = run(TINY, &["root tiny::tiny\n"], Mode::Check).unwrap();
    assert_eq!(r, "reject tiny::tiny Root tiny::tiny: a root needs a ct:: attribute\n");
    let r = run(&tiny_with("\"#[ct::secret(zz)]\""), &["root tiny::tiny\n"], Mode::Check).unwrap();
    assert!(r.starts_with("reject tiny::tiny Attr tiny::tiny: unknown parameter name zz"), "{r}");
    // a label line instead of the attribute; both is an error
    let r = run(TINY, &["root tiny::tiny\nlabel tiny::tiny public(a,i)\n"], Mode::Check).unwrap();
    assert!(r.contains("root tiny::tiny ok\n"), "{r}");
    let r = run(&d, &["root tiny::tiny\nlabel tiny::tiny public(a,i)\n"], Mode::Check).unwrap();
    assert!(r.contains("both ct:: attributes and a manifest label line"), "{r}");
}

#[test]
fn hard_errors() {
    assert!(run(TINY, &["root other::f\n"], Mode::Check).unwrap_err().contains("no manifest root for analysed crate tiny"));
    assert!(run(TINY, &["root tiny::tiny\nghost tiny::opt\n"], Mode::Check).unwrap_err().contains("ghost names only"));
    assert!(run(b"{", &["root tiny::tiny\n"], Mode::Check).unwrap_err().starts_with("dump:"));
    assert!(run(TINY, &["intr a::b VecLen\n"], Mode::Check).unwrap_err().contains("obsolete"));
    // a cost root that names no fn is a hard error; none at all is an empty report
    assert!(run(TINY, &["cost-root tiny::nope\n"], Mode::Cost).unwrap_err().starts_with("Root tiny::nope"));
    assert_eq!(run(TINY, &["root tiny::tiny\n"], Mode::Cost).unwrap(), "");
    assert!(run(TINY, &[], Mode::Selftest(vec![])).is_err());
}

#[test]
fn cost_report() {
    let r = run(TINY, &["cost-root tiny::tiny\ncost-root tiny::call\n"], Mode::Cost).unwrap();
    let ls: Vec<&str> = r.lines().collect();
    assert_eq!(ls.len(), 2, "{r}");
    assert!(ls.iter().all(|l| l.starts_with("bounded tiny::") && l.contains(" deg=0 steps <= ")), "{r}");
}

/// A root whose MIR does not meet `typed`'s rules has no bound: `tiny::tiny` reading `_5` before any write of it, or
/// writing a `u8` to a `usize` local. (rustc emits neither; the core program of each is still bounded.)
#[test]
fn cost_needs_typed_mir() {
    let t = std::str::from_utf8(TINY).unwrap();
    for (from, to) in [
        (r#"{"Assign":[{"local":5,"projection":[]},{"BinaryOp":["BitAnd""#, r#"{"Assign":[{"local":2,"projection":[]},{"BinaryOp":["BitAnd""#),
        (r#"{"Assign":[{"local":4,"projection":[]},{"Use""#, r#"{"Assign":[{"local":2,"projection":[]},{"Use""#),
    ] {
        assert_eq!(t.matches(from).count(), 1, "{from}");
        let r = run(t.replacen(from, to, 1).as_bytes(), &["cost-root tiny::tiny\n"], Mode::Cost).unwrap();
        assert_eq!(r, "none tiny::tiny MirNotTyped\n");
    }
}

/// A root with an operation that can be UB and no guard that rules it out has no bound (`guard_x::guarded_root`):
/// `tiny::tiny`'s index with rustc's bounds check too wide, too long, inverted, or of another local; its `& 3` made `/ 0`;
/// `atk_secret_option` reading `Some`'s field on `None`'s branch, or with `Some` sent to `Unreachable`. (rustc emits none
/// of these.) Its `& 3` made `/ 3` keeps the bound: the constant divisor is its own guard.
#[test]
fn cost_needs_guards() {
    let edit = |src: &[u8], at: &str, from: &str, to: &str| {
        let t = std::str::from_utf8(src).unwrap();
        let i = t.find(at).unwrap();
        let j = i + t[i..].find(from).unwrap_or_else(|| panic!("{from}"));
        format!("{}{to}{}", &t[..j], &t[j + from.len()..])
    };
    let cost = |t: String, r: &str| run(t.as_bytes(), &[&format!("cost-root {r}\n")], Mode::Cost).unwrap();
    let div = edit(TINY, "", r#""BitAnd""#, r#""Div""#);
    assert!(cost(div.clone(), "tiny::tiny").starts_with("bounded tiny::tiny deg=0 "));
    for t in [
        edit(TINY, "", r#"["Lt","#, r#"["Le","#),
        edit(TINY, r#"["Lt","#, r#""bytes":[4,"#, r#""bytes":[5,"#),
        edit(TINY, r#""Assert""#, r#""expected":true"#, r#""expected":false"#),
        edit(TINY, "", r#"{"Index":5}"#, r#"{"Index":2}"#),
        edit(div.as_bytes(), r#"["Div","#, r#""bytes":[3,"#, r#""bytes":[0,"#),
    ] {
        assert_eq!(cost(t, "tiny::tiny"), "none tiny::tiny MirUnguarded\n");
    }
    let (opt, at) = ("ctattack::fx::atk_secret_option", r#""key":"ctattack::fx::atk_secret_option""#);
    let sw = r#""branches":[[0,2],[1,3]],"otherwise":1"#;
    assert!(cost(edit(ATTACK, at, sw, sw), opt).starts_with("bounded "));
    for to in [r#""branches":[[0,3],[1,2]],"otherwise":1"#, r#""branches":[[0,2],[1,1]],"otherwise":3"#, r#""branches":[[0,2]],"otherwise":1"#] {
        assert_eq!(cost(edit(ATTACK, at, sw, to), opt), format!("none {opt} MirUnguarded\n"));
    }
}

/// A constant-time root needs the same guards and types: `tiny::tiny` as above; and `muts::put` (data/muts.rs), which writes `b[0]`
/// and `a[i]` behind two `&mut [u8]`, with `a`'s index checked against `b`'s length, `b`'s against `a`'s, or a check of the wrong
/// side. A leak is told before either.
#[test]
fn ct_needs_guards() {
    let edit = |src: &[u8], from: &str, to: &str| {
        let t = std::str::from_utf8(src).unwrap();
        assert!(t.contains(from), "{from}");
        t.replacen(from, to, 1).into_bytes()
    };
    let ct = |t: &[u8], m: &str| run(t, &[m], Mode::Check).unwrap();
    let t = "root tiny::tiny\nlabel tiny::tiny secret(a) public(i)\n";
    assert_eq!(ct(&edit(TINY, r#"["Lt","#, r#"["Le","#), t), "reject tiny::tiny MirUnguarded\n");
    let untyped = edit(TINY, r#"{"Assign":[{"local":5,"projection":[]},{"BinaryOp":["BitAnd""#, r#"{"Assign":[{"local":2,"projection":[]},{"BinaryOp":["BitAnd""#);
    assert_eq!(ct(&untyped, t), "reject tiny::tiny MirNotTyped\n");
    let m = "root muts::put\nlabel muts::put secret(a,b,x) public(i)\n";
    let len = |l: u32| format!(r#"["PtrMetadata",{{"Copy":{{"local":{l},"projection":[]}}"#);
    assert!(ct(MUTS, m).contains("root muts::put ok\n"));
    assert_eq!(ct(&edit(MUTS, &len(1), &len(2)), m), "reject muts::put MirUnguarded\n");
    assert_eq!(ct(&edit(MUTS, &len(2), &len(1)), m), "reject muts::put MirUnguarded\n");
    assert_eq!(ct(&edit(MUTS, r#""expected":true"#, r#""expected":false"#), m), "reject muts::put MirUnguarded\n");
    let leak = ct(&edit(MUTS, &len(1), &len(2)), "root muts::put\nlabel muts::put secret(a,b,x,i)\n");
    assert!(leak.contains("reject muts::put Secret") && !leak.contains("MirUnguarded"), "{leak}");
}

// ------------------------------------------------------------------ report helpers (review M5)

/// `tiny.json` renamed to crate `c` (its fns keep their `tiny::` paths).
fn tiny_as(c: &str) -> Vec<u8> {
    let t = std::str::from_utf8(TINY).unwrap();
    assert!(t.starts_with("{\"crate\":\"tiny\""));
    t.replacen("{\"crate\":\"tiny\"", &format!("{{\"crate\":\"{c}\""), 1).into_bytes()
}

#[test]
fn ghost_line_crate_rule() {
    // the fixtures' shim is allowed in its own crate; vest_lib's line is not allowed in vest_lib
    assert_eq!(run(&tiny_as("ct_fixtures"), &["ghost ct_fixtures::ct::ghost_fallback\n"], Mode::Cost).unwrap(), "");
    let e = run(&tiny_as("vest_lib"), &["ghost vest_lib::prelude::Ghost::assume_new_fallback\n"], Mode::Cost).unwrap_err();
    assert!(e.contains("a ghost line inside the analysed crate"), "{e}");
    assert_eq!(run(TINY, &["ghost vest_lib::prelude::Ghost::assume_new_fallback\n"], Mode::Cost).unwrap(), "");
}

#[test]
fn names_crate_boundaries() {
    let n = |p: &str, c: &str| names_crate(&v(p), &v(c));
    assert!(n("crypto::f", "crypto"));
    assert!(n("<std::vec::Vec<u8> as crypto::T>::f", "crypto"));
    assert!(!n("notcrypto::f", "crypto"));
    assert!(!n("crypto_x::f", "crypto"));
    assert!(!n("xcrypto::f", "crypto"));
    assert!(!n("crypto", "crypto"));
}

#[test]
fn reject_dedupe_keeps_first_per_two_words() {
    let ts = vs(&["Unsupported a.rs:1 f: x", "Unsupported a.rs:1 f: y", "Unsupported a.rs:2 f: x", "Unresolved a.rs:1 f calls g"]);
    assert_eq!(dedupe(&ts), vs(&["Unsupported a.rs:1 f: x", "Unsupported a.rs:2 f: x", "Unresolved a.rs:1 f calls g"]));
}

#[test]
fn glue_rejects_at_the_drop_site() {
    let gs = vec![(v("std::ptr::drop_glue::<T>"), v("src/lib.rs:7"), v("c::f"))];
    let (p, site) = at_drop(&gs, &v("std::ptr::drop_glue::<T>"), &v("ptr/mod.rs:823"));
    assert_eq!((s(&p), s(&site)), ("c::f".to_string(), "src/lib.rs:7".to_string()));
    let (p, site) = at_drop(&gs, &v("c::g"), &v("src/lib.rs:3"));
    assert_eq!((s(&p), s(&site)), ("c::g".to_string(), "src/lib.rs:3".to_string()));
    match remap(&gs, &Reject::Unresolved { path: v("std::ptr::drop_glue::<T>"), callee: v("<T as Drop>::drop"), site: v("ptr/mod.rs:823") }) {
        Reject::Unresolved { path, callee, site } => assert_eq!((s(&path), s(&callee), s(&site)), ("c::f".into(), "<T as Drop>::drop".into(), "src/lib.rs:7".into())),
        _ => panic!(),
    }
}

#[test]
fn two_checked_lines_for_one_path_is_an_error() {
    let mut cks = Vec::new();
    assert!(one_checked(&mut cks, &v("c::f"), &v("checked c::f secret=k ret=p\n")).is_ok());
    assert!(one_checked(&mut cks, &v("c::f"), &v("checked c::f secret=k ret=p\n")).is_ok());
    assert!(one_checked(&mut cks, &v("c::f"), &v("checked c::f secret= ret=p\n")).unwrap_err().starts_with(b"two different checked lines"));
}
