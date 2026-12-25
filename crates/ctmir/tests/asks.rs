//! `ctmir::asks` on a small dump, `data/asks.json`: quic::f calls Vec::push in two blocks, which calls `__rust_alloc`; quic::g calls quic::f.
use ctmir::asks::asks_pipeline;

const DUMP: &str = include_str!("data/asks.json");
const F: &str = "ask 2 quic::f -> std::vec::Vec::push\n";

fn run(dump: &str, pin: &str) -> Result<usize, String> {
    asks_pipeline(&vec![dump.as_bytes().to_vec()], &pin.as_bytes().to_vec()).map_err(|e| String::from_utf8(e).unwrap())
}

fn refused(dump: &str, pin: &str, why: &str) {
    let e = run(dump, pin).unwrap_err();
    assert!(e.contains(why), "{e}");
}

#[test]
fn as_pinned() { assert_eq!(run(DUMP, &format!("# a comment\n{F}")), Ok(1)); }

/// quic::g has no line of its own: what it calls is a workspace fn, which has one.
#[test]
fn a_site_not_pinned() { refused(DUMP, "", "+ ask 2 quic::f -> std::vec::Vec::push"); }

#[test]
fn a_block_more() { refused(DUMP, "ask 1 quic::f -> std::vec::Vec::push\n", "+ ask 2 quic::f"); }

#[test]
fn a_stale_line() { refused(DUMP, &format!("{F}ask 1 quic::g -> quic::f\n"), "- ask 1 quic::g -> quic::f"); }

#[test]
fn a_quiet_leaf() { assert_eq!(run(DUMP, "quiet alloc::alloc::__rust_alloc\n"), Ok(0)); }

/// A call the dump does not resolve is a site.
#[test]
fn an_unresolved_call() {
    let d = DUMP.replace("\"resolved\":11", "\"resolved\":null");
    assert_ne!(d, DUMP);
    refused(&d, "quiet alloc::alloc::__rust_alloc\n", "+ ask 2 quic::f -> ?");
}

/// A workspace fn whose body no dump has.
#[test]
fn a_fn_without_a_body() {
    let d = DUMP.replace("\"krate\":\"alloc\",\"path\":\"alloc::alloc::__rust_alloc\"", "\"krate\":\"tls\",\"path\":\"alloc::alloc::__rust_alloc\"");
    assert_ne!(d, DUMP);
    refused(&d, "", "no dump has the body of alloc::alloc::__rust_alloc");
}
