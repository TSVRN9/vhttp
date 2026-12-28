//! The cost clause: `x_turn`'s fixed term is still far above its other terms (finding MC-7).
//!
//! The fixed term is six unit shares (`c_unit_share`, 2^46) and 2048 polls' shares (about 2^38), 9.8e14 ticks: eleven
//! days at one tick a nanosecond. The byte term is under a fifth of it at the caps and the level terms under a
//! hundred-thousandth, so a turn may still cost five hundred times the square of the bytes it moves and meet its bound.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;

verus! {

/// Eleven days of nanoseconds.
pub open spec fn eleven_days_ns() -> nat {
    11 * 24 * 3600 * 1_000_000_000nat
}

/// MC-7: the bound of a turn that receives and sends nothing on a server of size 0 is over eleven days at 1 ns a tick, and
/// every turn's bound (`X_TURN`) is within a fifth of it: the terms in `d` and `log n` still say little.
pub proof fn lemma_turn_bound_is_a_constant()
    ensures
        x_turn(0, 0, 0) >= eleven_days_ns(),
        5 * (X_TURN() - x_turn(0, 0, 0)) <= x_turn(0, 0, 0),
{
    lemma_turn_values();
    lemma_theorem_mem_values();
    assert(log2(0) == 0);
    assert(log2(0x100_0000) == 24) by (compute);
    let (by, un, lv, po) = (c_turn_byte(), c_turn_unit(), c_turn_level(), c_turn_poll());
    let k = 3 * (un + lv) + 2048 * (po + lv);
    assert(x_turn(0, 0, 0) == by + k) by {
        assert(MAX_POLLS == 1024);
    }
    let d: nat = (MAX_POLLS * MAX_DATAGRAM) as nat;
    assert(X_TURN() == by * 1294336 + (3 * (un + lv * 25) + 2048 * (po + lv * 25))) by {
        assert(MAX_POLLS == 1024 && MAX_RECV == 65535 && d == 1228800);
    }
}

/// MC-7: a turn that costs five hundred times the square of its bytes meets the bound, at every size.
pub proof fn lemma_quadratic_turn_fits(d_in: nat, d_out: nat, n: nat)
    requires
        d_in <= MAX_RECV,
        d_out <= MAX_POLLS * MAX_DATAGRAM,
    ensures
        500 * ((d_in + d_out) * (d_in + d_out)) <= x_turn(d_in, d_out, n),
{
    lemma_turn_values();
    let d = d_in + d_out;
    let m: nat = (MAX_RECV + MAX_POLLS * MAX_DATAGRAM) as nat;
    assert(m == 1294335);
    let m1 = m;
    assert(d * d <= m1 * m1) by (nonlinear_arith)
        requires
            d <= m1,
    ;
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
    let k = 3 * (c_turn_unit() + l) + 2048 * (c_turn_poll() + l);
    assert(MAX_POLLS == 1024);
    assert(x_turn(d_in, d_out, n) == b + k);
}

} // verus!
