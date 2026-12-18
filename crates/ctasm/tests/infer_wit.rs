//! `infer_gfm::wit` (NUMB4): an equality held as two opposite rows is pivoted exactly, so a goal that needs it is
//! found even when Fourier-Motzkin's pairs would exceed the cap.
use ctasm::gdom::EV;
use ctasm::infer_gfm::{wit, Row};
use ctasm::isa::Gpr;
use ctasm::rel::Var;

fn row(ts: &[(EV, i128)], c: i128, k: u64) -> Row {
    Row { ts: ts.to_vec(), c, li: vec![(k, 1)], le: Vec::new() }
}

#[test]
fn wit_equality_pivot() {
    let (x, y) = (EV::Post(Var::G(Gpr::Rdi)), EV::Post(Var::G(Gpr::Rcx)));
    // x - y <= 0, y - x <= 0 (x == y), y - 5 <= 0; goal x - 5 <= 0
    let rows = vec![row(&[(x, 1), (y, -1)], 0, 0), row(&[(x, -1), (y, 1)], 0, 1), row(&[(y, 1)], -5, 2)];
    let mut fuel = 1_000;
    // cap 4: the three rows and the goal's negation fill it, so only an exact pivot can proceed
    assert!(wit(&rows, &vec![(x, 1)], -5, 4, &mut fuel).is_some());
    let mut fuel = 1_000;
    assert!(wit(&rows, &vec![(x, 1)], -4, 4, &mut fuel).is_none());
}
