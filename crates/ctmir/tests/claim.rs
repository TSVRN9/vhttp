//! ct-front's command line (`front`) and the shipped build's pins (`claim`): what each decision refuses. The passing case
//! over the real dumps is scripts/ct-check.sh's `ct-front claim` run.
use ctmir::claim::{dump_name_x, e9_man, e9_pins_x, labels_x, only_x, os_seen, out_name_x, rep_new, steps_x, verdict, CHECK, ND, NR, NT};
use ctmir::claim_text::{number, texts_x};
use ctmir::front::{reads, run};

const TINY: &[u8] = include_bytes!("data/tiny.json");

fn v(x: &str) -> Vec<u8> { x.as_bytes().to_vec() }
fn vs(xs: &[&str]) -> Vec<Vec<u8>> { xs.iter().map(|x| v(x)).collect() }
fn s(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }
fn ls(x: &str) -> Vec<Vec<u8>> { rep_new(v(x)).ls }

fn refused<T>(r: Result<T, Vec<u8>>, want: &str) {
    match r {
        Ok(_) => panic!("accepted, wanted: {want}"),
        Err(e) => assert!(s(&e).contains(want), "{:?} lacks {want:?}", s(&e)),
    }
}

// ------------------------------------------------------------------ the selftests' steps

const STEPS: &str = "# a comment\nwire pass wire::a steps=40\nwire pass wire::b panic\nwire pass wire::c steps=20\nh3 pass h3::d steps=1\n";
const VECS: &str = "# v\nwire::a 1 => 1\nwire::b 1 => panic\nwire::c 1 => 1\nh3::d => 1\n";
const REP: &str = "pass wire::a steps=40\npass wire::b panic\npass wire::c steps=20\n";

fn steps(c: &str, rep: &str, pin: &str, budget: &str, vecs: &str) -> Result<usize, Vec<u8>> {
    steps_x(c.as_bytes(), &ls(rep), &v(pin), &v(budget), &v(vecs))
}

#[test]
fn steps_as_pinned() { assert_eq!(steps("wire", REP, STEPS, "wire\t60\n", VECS).map_err(|e| s(&e)), Ok(3)); }

#[test]
fn steps_differ() {
    let d = "tools/ct-driver/expected-steps.txt";
    refused(steps("wire", &REP.replace("=20", "=21"), STEPS, "wire\t60\n", VECS), d);
    refused(steps("wire", &REP.replace("b panic", "b steps=3"), STEPS, "wire\t60\n", VECS), d); // a panic vector completes
    refused(steps("wire", &REP.replace("pass wire::c steps=20\n", ""), STEPS, "wire\t60\n", VECS), d);
    refused(steps("wire", &format!("{REP}pass wire::e steps=1\n"), STEPS, "wire\t60\n", VECS), d);
    refused(steps("quic", REP, STEPS, "quic\t60\n", VECS), "no line of this run");
}

#[test]
fn a_vector_fails() { refused(steps("wire", &REP.replace("pass wire::b panic", "fail wire::b got 1"), STEPS, "wire\t60\n", VECS), "a vector failed: fail wire::b"); }

#[test]
fn budget_differs() {
    refused(steps("wire", REP, STEPS, "wire\t61\n", VECS), "does not pin this run's total, which is 60");
    refused(steps("wire", REP, STEPS, "wire\t59\n", VECS), "does not pin this run's total, which is 60");
    refused(steps("wire", REP, STEPS, "h3\t60\n", VECS), "does not pin");
    refused(steps("wire", REP, STEPS, "wire\t60\nwire\t61\n", VECS), "does not pin"); // two pins
    refused(steps("wire", REP, STEPS, "wire\t6o\n", VECS), "does not pin");
}

#[test]
fn malformed_pass_line() {
    let both = |a: &str, b: &str| (REP.replace(a, b), STEPS.replace(a, b));
    let (r, p) = both("=20", "=2x");
    refused(steps("wire", &r, &p, "wire\t60\n", VECS), "malformed pass line");
    let (r, p) = both("=20", "=20 ");
    refused(steps("wire", &r, &p, "wire\t60\n", VECS), "malformed pass line");
}

#[test]
fn a_vector_not_run() { refused(steps("wire", REP, STEPS, "wire\t60\n", &format!("{VECS}wire::z 1 => 1\n")), "not one pass line per vector"); }

// ------------------------------------------------------------------ the CT checks' labels

const CT: &str = "checked crypto::f secret=x ret=s\ndeclassify crypto::f bb1\nroot crypto::f ok\n";

#[test]
fn labels_as_pinned() { assert!(labels_x(b"crypto", &ls(CT), &ls("checked crypto::f secret=x ret=s"), &ls(CT)).is_ok()); }

#[test]
fn labels_differ() {
    let want = ls("checked crypto::f secret=x ret=s");
    let c = |r: &str| labels_x(b"crypto", &ls(r), &want, &ls(CT));
    refused(c(&CT.replace("secret=x", "secret=")), "the pinned labels");
    refused(c(&CT.replace("checked crypto::f secret=x ret=s\n", "")), "the pinned labels");
    refused(c(""), "the pinned labels");
    refused(c(&format!("{CT}reject crypto::g SecretSwitch a.rs:1\n")), "reject crypto::g SecretSwitch");
    refused(c(&format!("{CT}declassify crypto::g bb2\n")), "a declassify site crypto's report does not hold");
}

// ------------------------------------------------------------------ E9's pins

fn e9_report() -> String {
    let mut r = String::new();
    for i in 1..ND { if i != 5 { r += &format!("e9 {}::f ok\n", s(dump_name_x(i))); } }
    r + "e9 h3::g Unresolved x\ne9-entry os::main ok\n"
}
const E9PIN: &str = "e9 h3::g Unresolved x\ne9-entry os::main ok\n";

#[test]
fn e9_as_pinned() { assert_eq!(e9_pins_x(&ls(&e9_report()), &ls(E9PIN), false).map_err(|e| s(&e)), Ok(())); }

#[test]
fn e9_differs() {
    let r = e9_report();
    refused(e9_pins_x(&ls(&format!("{r}e9 quic::h Unresolved y\n")), &ls(E9PIN), false), "does not pin: e9 quic::h");
    refused(e9_pins_x(&ls(&r), &ls(&format!("{E9PIN}e9 tls::k Unresolved\n")), false), "no culprit of this run: e9 tls::k");
    refused(e9_pins_x(&ls(&r), &ls(&format!("{E9PIN}e9 h3::f ok\n")), false), "no culprit of this run: e9 h3::f ok");
    refused(e9_pins_x(&ls(&r), &ls(E9PIN), true), "the report's verdict is not");
    refused(e9_pins_x(&ls("e9-entry os::main ok\n"), &ls("e9-entry os::main ok\n"), false), "the report's verdict is not");
    refused(e9_pins_x(&ls(&r.replace("e9 quic::f ok\n", "")), &ls(E9PIN), false), "no ok root in crate quic");
}

#[test]
fn e9_run_manifest() {
    let man = "member os\nexternal std\n";
    let run = |r: &str| e9_man(&v(man), &v(r));
    assert!(run(&format!("{man}verus-args a b\nverus-args c\n")).is_ok());
    refused(run("member os\nverus-args a\n"), "does not start with");
    refused(run(&format!("{man}external evil\n")), "no verus-args record");
    refused(e9_man(&v("verus-args a\n"), &v("verus-args a\n")), "e9-crates.txt holds a verus-args line");
}

#[test]
fn e9_reads_os() {
    assert!(os_seen(&ls("e9 <os::Io as shell::Io>::clock Unverified\ne9-entry os::main ok\n")));
    assert!(!os_seen(&ls("e9 h3::f ok\ne9-entry os::main ok\n")));
    assert!(!os_seen(&ls("e9 os::f ok\n")));
}

// ------------------------------------------------------------------ the generated label files, the targets, the paths

#[test]
fn only_one_kind() {
    assert!(only_x(&v("# c\n\nlabel a::f secret(x)\n  label a::g public(y) # d\n"), b"label"));
    assert!(only_x(&v(""), b"label"));
    for l in ["root a::f", "ghost ct_fixtures::ct::ghost_fallback", "declassify a::ct::declassify", "translate-crate a", "labels a::f"] {
        assert!(!only_x(&v(&format!("label a::f secret(x)\n{l}\n")), b"label"), "{l}");
    }
}

/// scripts/verify.sh hands `declassify-gate.sh` crypto's CT report by this path.
#[test]
fn report_paths() {
    assert_eq!(s(out_name_x(CHECK)), "/crypto/report-crypto.txt");
    let names: std::collections::BTreeSet<_> = (0..NR + 2).map(out_name_x).collect();
    assert_eq!(names.len(), NR + 2);
}

#[test]
fn numbers() {
    assert_eq!(number(b"x0120", 1), Some(120));
    assert_eq!(number(b"18446744073709551615", 0), Some(u64::MAX));
    for b in ["", "1x", "18446744073709551616"] { assert_eq!(number(b.as_bytes(), 0), None, "{b}"); }
}

// ------------------------------------------------------------------ the cost lines

#[test]
fn cost_verdicts_sorted() {
    let r = texts_x(&ls("none b::g CalleeNone(3)\nbounded b::f deg=0 steps <= 7\n"), &ls(""), &ls("bounded a::f deg=1 steps <= 2*len(b)\n"));
    assert_eq!(r.iter().map(|x| s(x)).collect::<Vec<_>>(), ["bounded a::f deg=1 len(b)", "bounded b::f deg=0", "none b::g CalleeNone"]);
}

#[test]
fn cost_verdict_text() {
    for (l, want) in [
        ("bounded a::f deg=1 steps <= 12*len(b) + 7", "bounded a::f deg=1 len(b)"),
        ("bounded a::f deg=0 steps <= 7", "bounded a::f deg=0"),
        ("bounded a::f deg=2 steps <= 3*len(b)*len(c) + 2*sat(len(b) - 4) + 7", "bounded a::f deg=2 len(b)*len(c) sat(len(b) - 4)"),
        ("none a::f CalleeNone(12)", "none a::f CalleeNone"),
        ("none a::f Unsupported some text", "none a::f Unsupported"),
        ("cost-rel a::f k1=2 k0=3", "cost-rel a::f k1=2 k0=3"),
    ] { assert_eq!(s(&verdict(&v(l))), want); }
}

// ------------------------------------------------------------------ the command line

fn code(args: &[&str], fs: Vec<Vec<u8>>) -> (u8, usize, String) {
    let o = run(&vs(args), fs);
    (o.code, o.writes.len(), s(&o.err))
}

#[test]
fn reads_in_order() {
    let r = |a: &[&str]| reads(&vs(a)).iter().map(|x| s(x)).collect::<Vec<_>>();
    assert_eq!(r(&["check", "d", "o", "m", "n"]), ["d", "m", "n"]);
    assert_eq!(r(&["selftest=v", "d", "o", "m"]), ["v", "d", "m"]);
    assert_eq!(r(&["e9=m", "d", "o", "e"]), ["m", "d", "e"]);
    assert_eq!(r(&["taint=t,m,n", "d", "o", "e"]), ["t", "m", "n", "d", "e"]);
    assert!(r(&["chekc", "d", "o", "m"]).is_empty());
    let c = r(&["claim", "/r", "/o"]);
    assert_eq!(c.len(), ND + NT);
    assert!(c.iter().all(|p| p.starts_with("/r/") || p.starts_with("/o/")), "{c:?}");
}

#[test]
fn usage_errors() {
    for a in [&[][..], &["check"], &["check", "d", "o"], &["chekc", "d", "o", "m"], &["claim", "r"], &["claim", "r", "o", "x"]] {
        let (c, w, e) = code(a, vec![]);
        assert!(c == 1 && w == 0 && e.starts_with("ct-front: usage: "), "{a:?}: {c} {w} {e}");
    }
    assert_eq!(code(&["check", "d", "o", "m"], vec![TINY.to_vec()]), (1, 0, "ct-front: not every file was read\n".into()));
}

#[test]
fn one_report_or_none() {
    let o = run(&vs(&["check", "d", "o", "m"]), vec![TINY.to_vec(), v("")]);
    let (c, w, e) = code(&["check", "d", "o", "m"], vec![v("{"), v("")]);
    assert!(c == 1 && w == 0 && e.starts_with("ct-front: "), "{c} {w} {e}");
    if o.code == 0 { assert!(o.writes.len() == 1 && s(&o.writes[0].0) == "o"); } else { assert!(o.code == 1 && o.writes.is_empty()); }
}

/// `claim` over unreadable dumps: exit 1 with a reason, never a pass.
#[test]
fn claim_fails_closed() {
    let (c, _, e) = code(&["claim", "r", "o"], vec![v("{}"); ND + NT]);
    assert!(c == 1 && e.starts_with("ct-front: "), "{c} {e}");
    assert_eq!(code(&["claim", "r", "o"], vec![v("{}"); ND]).0, 1);
}
