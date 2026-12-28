//! The cost clause: `x_turn` bounds nothing an O(d + log n) bound should (finding MC-7).
//!
//! Its constant, `(MAX_POLLS + 2) * c_turn_unit()`, is 1026 * 2^47, about 1.4e17 ticks: more than four years at one tick
//! a nanosecond. The byte and level terms cannot reach a thousandth of it at the caps, so a turn may cost the square of
//! the bytes it moves, times ten thousand, or the square of the number of slots, and still meet its bound.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;

verus! {

/// Four years of nanoseconds.
pub open spec fn four_years_ns() -> nat {
    4 * 365 * 24 * 3600 * 1_000_000_000nat
}

/// MC-7: the bound of a turn that receives and sends nothing on a server of size 0 is over four years at 1 ns a tick, and
/// every turn's bound (`X_TURN`) is within a five hundredth of it: the terms in `d` and `log n` say nothing.
pub proof fn lemma_turn_bound_is_a_constant()
    ensures
        x_turn(0, 0, 0) >= four_years_ns(),
        500 * (X_TURN() - x_turn(0, 0, 0)) <= x_turn(0, 0, 0),
{
    lemma_turn_values();
    lemma_theorem_mem_values();
    assert(log2(0) == 0);
    assert(log2(0x100_0000) == 24) by (compute);
    let (by, un, lv) = (c_turn_byte(), c_turn_unit(), c_turn_level());
    assert(x_turn(0, 0, 0) == by + 1026 * (un + lv)) by (nonlinear_arith)
        requires
            log2(0) == 0,
            MAX_POLLS == 1024,
            x_turn(0, 0, 0) == by * (0nat + 0nat + 1) + (MAX_POLLS as nat + 2) * (un + lv * (log2(0) + 1)),
    ;
    let d: nat = (MAX_POLLS * MAX_DATAGRAM) as nat;
    assert(X_TURN() == by * 1294336 + 1026 * (un + lv * 25)) by (nonlinear_arith)
        requires
            log2(0x100_0000) == 24,
            MAX_POLLS == 1024,
            MAX_RECV == 65535,
            d == 1228800,
            X_TURN() == by * (MAX_RECV as nat + d + 1) + (MAX_POLLS as nat + 2) * (un + lv * (log2(0x100_0000) + 1)),
    ;
}

/// MC-7: a turn that costs ten thousand times the square of its bytes meets the bound, at every size.
pub proof fn lemma_quadratic_turn_fits(d_in: nat, d_out: nat, n: nat)
    requires
        d_in <= MAX_RECV,
        d_out <= MAX_POLLS * MAX_DATAGRAM,
    ensures
        10_000 * ((d_in + d_out) * (d_in + d_out)) <= x_turn(d_in, d_out, n),
{
    lemma_turn_values();
    let d = d_in + d_out;
    let m: nat = (MAX_RECV + MAX_POLLS * MAX_DATAGRAM) as nat;
    let m1 = m;
    assert(d * d <= m1 * m1) by (nonlinear_arith)
        requires
            d <= m1,
    ;
    assert(m == 1294335);
    assert(m1 * m1 == 1675303092225) by (nonlinear_arith)
        requires
            m1 == 1294335,
    ;
    let l = c_turn_level() * (log2(n) + 1);
    let b = c_turn_byte() * (d + 1);
    assert(l >= 0 && b >= 0) by (nonlinear_arith)
        requires
            l == c_turn_level() * (log2(n) + 1),
            b == c_turn_byte() * (d + 1),
    ;
    assert(x_turn(d_in, d_out, n) == b + 1026 * (c_turn_unit() + l));
}

} // verus!
