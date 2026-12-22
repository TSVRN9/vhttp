//! The forwarder check (`fwd_run::fwd_pipeline`) over `data/fwd-*.json`, MIR dumps of a small adapter and of the same adapter
//! with one change each (data/fwd.rs is their source). What `Ok((_, true))` means is proved (`fwd::forwards`); these runs show
//! that the changes a reviewer cares about reach the text, and that what the model does not read is refused.
use ctmir::fwd_run::fwd_pipeline;

const WANT: &[u8] = include_bytes!("data/fwd-expected.txt");

macro_rules! dump {
    ($c:literal) => { include_bytes!(concat!("data/fwd-", $c, ".json")).to_vec() };
}

fn text(b: Vec<u8>) -> String { String::from_utf8(b).unwrap() }

/// The report, and whether it is the reviewed file.
fn go(d: Vec<u8>) -> (String, bool) {
    let (r, ok) = fwd_pipeline(&vec![d], WANT).map_err(text).unwrap();
    (text(r), ok)
}

/// The change fails the check, and its lines (gone from the reviewed ones, new) are these.
#[track_caller]
fn differs(d: Vec<u8>, gone: &[&str], new: &[&str]) {
    let (r, ok) = go(d);
    assert!(!ok, "passed:\n{r}");
    let want = text(WANT.to_vec());
    for l in gone { assert!(want.lines().any(|x| x == *l) && !r.lines().any(|x| x == *l), "{l:?} still there:\n{r}"); }
    for l in new { assert!(!want.lines().any(|x| x == *l) && r.lines().any(|x| x == *l), "no {l:?}:\n{r}"); }
}

#[test]
fn as_reviewed() {
    let (r, ok) = go(dump!("base"));
    assert!(ok, "{r}");
}

#[test]
fn a_swapped_argument() { differs(dump!("swapped"), &[" r0 = out::set(p2, p3)"], &[" r0 = out::set(p3, p2)"]); }

#[test]
fn a_dropped_call() { differs(dump!("dropped"), &[" r0 = out::send(7:4, p2, p3)"], &[" return 0:8"]); }

#[test]
fn an_extra_call() { differs(dump!("extra"), &[" match tag(r0: std::result::Result)"], &[" r1 = out::send(7:4, p2, p3)"]); }

#[test]
fn a_changed_result() { differs(dump!("result"), &["   return 0:8"], &["   return 1:8"]); }

#[test]
fn an_unlisted_fn() { differs(dump!("unlisted"), &[], &["fn fwdfx::wipe"]); }

/// A reviewed file that names a fn the crate no longer has.
#[test]
fn a_listed_fn_that_is_gone() {
    let w = [WANT, b"fn fwdfx::gone\n return\n"].concat();
    assert!(!fwd_pipeline(&vec![dump!("base")], &w).unwrap().1);
}

/// What the model does not read is an error that names the fn, whatever the reviewed file says.
#[test]
fn refused() {
    for (d, e) in [(dump!("loop"), "at a loop or what a panic reaches: fwdfx::A::send"), (dump!("closure"), "at bb1: fwdfx::A::send"), (dump!("generic"), "no dump holds the body of fwdfx::wipe"),
        (dump!("spin"), "at a loop or what a panic reaches: fwdfx::wipe"), (dump!("dyn"), ": fwdfx::wipe"), (dump!("part"), "at bb0: fwdfx::wipe"),
        (dump!("write"), "at bb0: fwdfx::wipe")] {
        let r = text(fwd_pipeline(&vec![d], WANT).unwrap_err());
        assert!(r.ends_with(e), "{r}");
    }
    assert!(fwd_pipeline(&vec![b"{}".to_vec()], WANT).is_err());
}
