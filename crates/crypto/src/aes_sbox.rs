//! AES's S-box over sixteen bytes at once (FIPS 197 §5.1.1): the bytes are turned into eight planes of one bit each, and one circuit of
//! exclusive ors and ands works every byte in parallel, so there is no table, no branch and no index on a secret.
//!
//! Every gate is bitwise, so a lane (bit `j` of each plane) sees the circuit alone (`lemma_circuit_lane`), and a lane has 256 inputs,
//! which `compute` checks against `sbox` one by one.
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::aes::sbox;
use vstd::prelude::*;

verus! {

/// Bit `j` of `w`.
spec fn bt(w: u64, j: u64) -> u64 {
    (w >> j) & 1
}

proof fn bv_gates(j: u64)
    ensures
        forall|a: u64, b: u64| #[trigger] bt(a ^ b, j) == bt(a, j) ^ bt(b, j),
        forall|a: u64, b: u64| #[trigger] bt(a & b, j) == bt(a, j) & bt(b, j),
{
    assert forall|a: u64, b: u64| #[trigger] bt(a ^ b, j) == bt(a, j) ^ bt(b, j) by {
        assert(((a ^ b) >> j) & 1 == ((a >> j) & 1) ^ ((b >> j) & 1)) by (bit_vector);
    }
    assert forall|a: u64, b: u64| #[trigger] bt(a & b, j) == bt(a, j) & bt(b, j) by {
        assert(((a & b) >> j) & 1 == ((a >> j) & 1) & ((b >> j) & 1)) by (bit_vector);
    }
}

/// The S-box of FIPS 197 §5.1.1 without its constant 0x63, as gates over the bits of a byte, `x0` and `s0` the highest (J. Boyar and
/// R. Peralta, "A small depth-16 circuit for the AES S-box").
spec fn circuit(x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64, x6: u64, x7: u64) -> (u64, u64, u64, u64, u64, u64, u64, u64) {
    let y14 = x3 ^ x5;
    let y13 = x0 ^ x6;
    let y9 = x0 ^ x3;
    let y8 = x0 ^ x5;
    let t0 = x1 ^ x2;
    let y1 = t0 ^ x7;
    let y4 = y1 ^ x3;
    let y12 = y13 ^ y14;
    let y2 = y1 ^ x0;
    let y5 = y1 ^ x6;
    let y3 = y5 ^ y8;
    let t1 = x4 ^ y12;
    let y15 = t1 ^ x5;
    let y20 = t1 ^ x1;
    let y6 = y15 ^ x7;
    let y10 = y15 ^ t0;
    let y11 = y20 ^ y9;
    let y7 = x7 ^ y11;
    let y17 = y10 ^ y11;
    let y19 = y10 ^ y8;
    let y16 = t0 ^ y11;
    let y21 = y13 ^ y16;
    let y18 = x0 ^ y16;
    let t2 = y12 & y15;
    let t3 = y3 & y6;
    let t4 = t3 ^ t2;
    let t5 = y4 & x7;
    let t6 = t5 ^ t2;
    let t7 = y13 & y16;
    let t8 = y5 & y1;
    let t9 = t8 ^ t7;
    let t10 = y2 & y7;
    let t11 = t10 ^ t7;
    let t12 = y9 & y11;
    let t13 = y14 & y17;
    let t14 = t13 ^ t12;
    let t15 = y8 & y10;
    let t16 = t15 ^ t12;
    let t17 = t4 ^ t14;
    let t18 = t6 ^ t16;
    let t19 = t9 ^ t14;
    let t20 = t11 ^ t16;
    let t21 = t17 ^ y20;
    let t22 = t18 ^ y19;
    let t23 = t19 ^ y21;
    let t24 = t20 ^ y18;
    let t25 = t21 ^ t22;
    let t26 = t21 & t23;
    let t27 = t24 ^ t26;
    let t28 = t25 & t27;
    let t29 = t28 ^ t22;
    let t30 = t23 ^ t24;
    let t31 = t22 ^ t26;
    let t32 = t31 & t30;
    let t33 = t32 ^ t24;
    let t34 = t23 ^ t33;
    let t35 = t27 ^ t33;
    let t36 = t24 & t35;
    let t37 = t36 ^ t34;
    let t38 = t27 ^ t36;
    let t39 = t29 & t38;
    let t40 = t25 ^ t39;
    let t41 = t40 ^ t37;
    let t42 = t29 ^ t33;
    let t43 = t29 ^ t40;
    let t44 = t33 ^ t37;
    let t45 = t42 ^ t41;
    let z0 = t44 & y15;
    let z1 = t37 & y6;
    let z2 = t33 & x7;
    let z3 = t43 & y16;
    let z4 = t40 & y1;
    let z5 = t29 & y7;
    let z6 = t42 & y11;
    let z7 = t45 & y17;
    let z8 = t41 & y10;
    let z9 = t44 & y12;
    let z10 = t37 & y3;
    let z11 = t33 & y4;
    let z12 = t43 & y13;
    let z13 = t40 & y5;
    let z14 = t29 & y2;
    let z15 = t42 & y9;
    let z16 = t45 & y14;
    let z17 = t41 & y8;
    let t46 = z15 ^ z16;
    let t47 = z10 ^ z11;
    let t48 = z5 ^ z13;
    let t49 = z9 ^ z10;
    let t50 = z2 ^ z12;
    let t51 = z2 ^ z5;
    let t52 = z7 ^ z8;
    let t53 = z0 ^ z3;
    let t54 = z6 ^ z7;
    let t55 = z16 ^ z17;
    let t56 = z12 ^ t48;
    let t57 = t50 ^ t53;
    let t58 = z4 ^ t46;
    let t59 = z3 ^ t54;
    let t60 = t46 ^ t57;
    let t61 = z14 ^ t57;
    let t62 = t52 ^ t58;
    let t63 = t49 ^ t58;
    let t64 = z4 ^ t59;
    let t65 = t61 ^ t62;
    let t66 = z1 ^ t63;
    let s0 = t59 ^ t63;
    let s6 = t56 ^ t62;
    let s7 = t48 ^ t60;
    let t67 = t64 ^ t65;
    let s3 = t53 ^ t66;
    let s4 = t51 ^ t66;
    let s5 = t47 ^ t65;
    let s1 = t64 ^ s3;
    let s2 = t55 ^ t67;
    (s0, s1, s2, s3, s4, s5, s6, s7)
}

/// The gates of `circuit`, run.
#[verifier::spinoff_prover]
#[ct::secret(p)]
fn circuit_ct(p: [u64; 8]) -> (r: [u64; 8])
    ensures
        (r@[7], r@[6], r@[5], r@[4], r@[3], r@[2], r@[1], r@[0]) == circuit(p@[7], p@[6], p@[5], p@[4], p@[3], p@[2], p@[1], p@[0]),
{
    let (x0, x1, x2, x3) = (p[7], p[6], p[5], p[4]);
    let (x4, x5, x6, x7) = (p[3], p[2], p[1], p[0]);
    let y14 = x3 ^ x5;
    let y13 = x0 ^ x6;
    let y9 = x0 ^ x3;
    let y8 = x0 ^ x5;
    let t0 = x1 ^ x2;
    let y1 = t0 ^ x7;
    let y4 = y1 ^ x3;
    let y12 = y13 ^ y14;
    let y2 = y1 ^ x0;
    let y5 = y1 ^ x6;
    let y3 = y5 ^ y8;
    let t1 = x4 ^ y12;
    let y15 = t1 ^ x5;
    let y20 = t1 ^ x1;
    let y6 = y15 ^ x7;
    let y10 = y15 ^ t0;
    let y11 = y20 ^ y9;
    let y7 = x7 ^ y11;
    let y17 = y10 ^ y11;
    let y19 = y10 ^ y8;
    let y16 = t0 ^ y11;
    let y21 = y13 ^ y16;
    let y18 = x0 ^ y16;
    let t2 = y12 & y15;
    let t3 = y3 & y6;
    let t4 = t3 ^ t2;
    let t5 = y4 & x7;
    let t6 = t5 ^ t2;
    let t7 = y13 & y16;
    let t8 = y5 & y1;
    let t9 = t8 ^ t7;
    let t10 = y2 & y7;
    let t11 = t10 ^ t7;
    let t12 = y9 & y11;
    let t13 = y14 & y17;
    let t14 = t13 ^ t12;
    let t15 = y8 & y10;
    let t16 = t15 ^ t12;
    let t17 = t4 ^ t14;
    let t18 = t6 ^ t16;
    let t19 = t9 ^ t14;
    let t20 = t11 ^ t16;
    let t21 = t17 ^ y20;
    let t22 = t18 ^ y19;
    let t23 = t19 ^ y21;
    let t24 = t20 ^ y18;
    let t25 = t21 ^ t22;
    let t26 = t21 & t23;
    let t27 = t24 ^ t26;
    let t28 = t25 & t27;
    let t29 = t28 ^ t22;
    let t30 = t23 ^ t24;
    let t31 = t22 ^ t26;
    let t32 = t31 & t30;
    let t33 = t32 ^ t24;
    let t34 = t23 ^ t33;
    let t35 = t27 ^ t33;
    let t36 = t24 & t35;
    let t37 = t36 ^ t34;
    let t38 = t27 ^ t36;
    let t39 = t29 & t38;
    let t40 = t25 ^ t39;
    let t41 = t40 ^ t37;
    let t42 = t29 ^ t33;
    let t43 = t29 ^ t40;
    let t44 = t33 ^ t37;
    let t45 = t42 ^ t41;
    let z0 = t44 & y15;
    let z1 = t37 & y6;
    let z2 = t33 & x7;
    let z3 = t43 & y16;
    let z4 = t40 & y1;
    let z5 = t29 & y7;
    let z6 = t42 & y11;
    let z7 = t45 & y17;
    let z8 = t41 & y10;
    let z9 = t44 & y12;
    let z10 = t37 & y3;
    let z11 = t33 & y4;
    let z12 = t43 & y13;
    let z13 = t40 & y5;
    let z14 = t29 & y2;
    let z15 = t42 & y9;
    let z16 = t45 & y14;
    let z17 = t41 & y8;
    let t46 = z15 ^ z16;
    let t47 = z10 ^ z11;
    let t48 = z5 ^ z13;
    let t49 = z9 ^ z10;
    let t50 = z2 ^ z12;
    let t51 = z2 ^ z5;
    let t52 = z7 ^ z8;
    let t53 = z0 ^ z3;
    let t54 = z6 ^ z7;
    let t55 = z16 ^ z17;
    let t56 = z12 ^ t48;
    let t57 = t50 ^ t53;
    let t58 = z4 ^ t46;
    let t59 = z3 ^ t54;
    let t60 = t46 ^ t57;
    let t61 = z14 ^ t57;
    let t62 = t52 ^ t58;
    let t63 = t49 ^ t58;
    let t64 = z4 ^ t59;
    let t65 = t61 ^ t62;
    let t66 = z1 ^ t63;
    let s0 = t59 ^ t63;
    let s6 = t56 ^ t62;
    let s7 = t48 ^ t60;
    let t67 = t64 ^ t65;
    let s3 = t53 ^ t66;
    let s4 = t51 ^ t66;
    let s5 = t47 ^ t65;
    let s1 = t64 ^ s3;
    let s2 = t55 ^ t67;
    [s7, s6, s5, s4, s3, s2, s1, s0]
}

/// A lane of the circuit is the circuit of the lane.
#[verifier::spinoff_prover]
proof fn lemma_circuit_lane(x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64, x6: u64, x7: u64, j: u64)
    ensures
        ({
            let r = circuit(x0, x1, x2, x3, x4, x5, x6, x7);
            (bt(r.0, j), bt(r.1, j), bt(r.2, j), bt(r.3, j), bt(r.4, j), bt(r.5, j), bt(r.6, j), bt(r.7, j))
        }) == circuit(bt(x0, j), bt(x1, j), bt(x2, j), bt(x3, j), bt(x4, j), bt(x5, j), bt(x6, j), bt(x7, j)),
{
    hide(bt);
    bv_gates(j);
}

/// Bit `k` of `x`.
spec fn bit8(x: u8, k: u8) -> u64 {
    ((x >> k) & 1) as u64
}

/// The circuit on the bits of `x` gives those of `sbox(x) ^ 0x63`.
spec fn lane_ok(x: u8) -> bool {
    let y = sbox(x) ^ 0x63;
    circuit(bit8(x, 7), bit8(x, 6), bit8(x, 5), bit8(x, 4), bit8(x, 3), bit8(x, 2), bit8(x, 1), bit8(x, 0)) == (
        bit8(y, 7), bit8(y, 6), bit8(y, 5), bit8(y, 4), bit8(y, 3), bit8(y, 2), bit8(y, 1), bit8(y, 0))
}

spec fn lanes_ok(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    lo >= hi || lane_ok(lo as u8) && lanes_ok(lo + 1, hi)
}

proof fn lemma_lanes_elem(lo: nat, hi: nat, x: nat)
    requires
        lanes_ok(lo, hi),
        lo <= x < hi,
        x < 256,
    ensures
        lane_ok(x as u8),
    decreases x - lo,
{
    hide(lane_ok);
    if x > lo {
        lemma_lanes_elem(lo + 1, hi, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_0()
    ensures
        lanes_ok(0, 16),
{
    assert(lanes_ok(0, 16)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_1()
    ensures
        lanes_ok(16, 32),
{
    assert(lanes_ok(16, 32)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_2()
    ensures
        lanes_ok(32, 48),
{
    assert(lanes_ok(32, 48)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_3()
    ensures
        lanes_ok(48, 64),
{
    assert(lanes_ok(48, 64)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_4()
    ensures
        lanes_ok(64, 80),
{
    assert(lanes_ok(64, 80)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_5()
    ensures
        lanes_ok(80, 96),
{
    assert(lanes_ok(80, 96)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_6()
    ensures
        lanes_ok(96, 112),
{
    assert(lanes_ok(96, 112)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_7()
    ensures
        lanes_ok(112, 128),
{
    assert(lanes_ok(112, 128)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_8()
    ensures
        lanes_ok(128, 144),
{
    assert(lanes_ok(128, 144)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_9()
    ensures
        lanes_ok(144, 160),
{
    assert(lanes_ok(144, 160)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_10()
    ensures
        lanes_ok(160, 176),
{
    assert(lanes_ok(160, 176)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_11()
    ensures
        lanes_ok(176, 192),
{
    assert(lanes_ok(176, 192)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_12()
    ensures
        lanes_ok(192, 208),
{
    assert(lanes_ok(192, 208)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_13()
    ensures
        lanes_ok(208, 224),
{
    assert(lanes_ok(208, 224)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_14()
    ensures
        lanes_ok(224, 240),
{
    assert(lanes_ok(224, 240)) by (compute_only);
}

#[verifier::spinoff_prover]
proof fn lemma_lanes_15()
    ensures
        lanes_ok(240, 256),
{
    assert(lanes_ok(240, 256)) by (compute_only);
}

/// The circuit is the S-box on each of the 256 bytes.
proof fn lemma_lane(x: u8)
    ensures
        lane_ok(x),
{
    hide(lane_ok);
    hide(lanes_ok);
    lemma_lanes_0();
    lemma_lanes_1();
    lemma_lanes_2();
    lemma_lanes_3();
    lemma_lanes_4();
    lemma_lanes_5();
    lemma_lanes_6();
    lemma_lanes_7();
    lemma_lanes_8();
    lemma_lanes_9();
    lemma_lanes_10();
    lemma_lanes_11();
    lemma_lanes_12();
    lemma_lanes_13();
    lemma_lanes_14();
    lemma_lanes_15();
    lemma_lanes_elem(16 * (x / 16) as nat, 16 * (x / 16) as nat + 16, x as nat);
}

/// The byte `j` of `w`, the lowest first.
spec fn by8(w: u64, j: u64) -> u8 {
    ((w >> ((8 * j) as u64)) & 0xff) as u8
}

/// Bit `8 i + j` of the result is bit `8 j + i` of `x`: the bytes of the one are the bit planes of the other.
#[ct::secret(x)]
fn transpose(x: u64) -> (r: u64)
    ensures
        forall|i: u64, j: u64| i < 8 && j < 8 ==> #[trigger] bit8(by8(r, i), j as u8) == bit8(by8(x, j), i as u8),
{
    let t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA;
    let x1 = x ^ t ^ (t << 7);
    let u = (x1 ^ (x1 >> 14)) & 0x0000_CCCC_0000_CCCC;
    let x2 = x1 ^ u ^ (u << 14);
    let v = (x2 ^ (x2 >> 28)) & 0x0000_0000_F0F0_F0F0;
    let r = x2 ^ v ^ (v << 28);
    proof {
        assert forall|i: u64, j: u64| i < 8 && j < 8 implies #[trigger] bit8(by8(r, i), j as u8) == bit8(by8(x, j), i as u8) by {
            assert(((((r >> ((8 * i) as u64)) & 0xff) as u8 >> (j as u8)) & 1) as u64 == ((((x >> ((8 * j) as u64)) & 0xff) as u8
                >> (i as u8)) & 1) as u64) by (bit_vector)
                requires
                    i < 8,
                    j < 8,
                    t == (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA,
                    x1 == x ^ t ^ (t << 7),
                    u == (x1 ^ (x1 >> 14)) & 0x0000_CCCC_0000_CCCC,
                    x2 == x1 ^ u ^ (u << 14),
                    v == (x2 ^ (x2 >> 28)) & 0x0000_0000_F0F0_F0F0,
                    r == x2 ^ v ^ (v << 28),
            ;
        }
    }
    r
}

/// Eight bytes as one word, the first lowest.
#[ct::secret(s0, s1, s2, s3, s4, s5, s6, s7)]
fn pack(s0: u8, s1: u8, s2: u8, s3: u8, s4: u8, s5: u8, s6: u8, s7: u8) -> (r: u64)
    ensures
        by8(r, 0) == s0 && by8(r, 1) == s1 && by8(r, 2) == s2 && by8(r, 3) == s3 && by8(r, 4) == s4 && by8(r, 5) == s5 && by8(r, 6)
            == s6 && by8(r, 7) == s7,
{
    let r = (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64) << 40)
        | ((s6 as u64) << 48) | ((s7 as u64) << 56);
    proof {
        assert(((r >> 0) & 0xff) as u8 == s0) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 8) & 0xff) as u8 == s1) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 16) & 0xff) as u8 == s2) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 24) & 0xff) as u8 == s3) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 32) & 0xff) as u8 == s4) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 40) & 0xff) as u8 == s5) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 48) & 0xff) as u8 == s6) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
        assert(((r >> 56) & 0xff) as u8 == s7) by (bit_vector)
            requires
                r == (s0 as u64) | ((s1 as u64) << 8) | ((s2 as u64) << 16) | ((s3 as u64) << 24) | ((s4 as u64) << 32) | ((s5 as u64)
                    << 40) | ((s6 as u64) << 48) | ((s7 as u64) << 56),
        ;
    }
    r
}

/// Byte `i` of `a` below byte `i` of `b`: lanes 0 to 7 are the one's bits, 8 to 15 the other's.
#[ct::secret(a, b)] #[ct::public(i)]
fn plane(a: u64, b: u64, i: u64) -> (r: u64)
    requires
        i < 8,
    ensures
        forall|j: u64| j < 8 ==> #[trigger] bt(r, j) == bit8(by8(a, i), j as u8),
        forall|j: u64| 8 <= j < 16 ==> #[trigger] bt(r, j) == bit8(by8(b, i), (j - 8) as u8),
{
    let k = 8 * i;
    let r = ((a >> k) & 0xff) | (((b >> k) & 0xff) << 8);
    proof {
        assert forall|j: u64| j < 8 implies #[trigger] bt(r, j) == bit8(by8(a, i), j as u8) by {
            assert((r >> j) & 1 == ((((a >> k) & 0xff) as u8 >> (j as u8)) & 1) as u64) by (bit_vector)
                requires
                    j < 8,
                    r == ((a >> k) & 0xff) | (((b >> k) & 0xff) << 8),
            ;
        }
        assert forall|j: u64| 8 <= j < 16 implies #[trigger] bt(r, j) == bit8(by8(b, i), (j - 8) as u8) by {
            assert((r >> j) & 1 == ((((b >> k) & 0xff) as u8 >> ((j - 8) as u8)) & 1) as u64) by (bit_vector)
                requires
                    8 <= j < 16,
                    r == ((a >> k) & 0xff) | (((b >> k) & 0xff) << 8),
            ;
        }
    }
    r
}

/// Two bytes with the same bits are the same.
proof fn lemma_bits_eq(x: u8, y: u8)
    requires
        forall|k: u8| k < 8 ==> #[trigger] bit8(x, k) == bit8(y, k),
    ensures
        x == y,
{
    assert(bit8(x, 0) == bit8(y, 0));
    assert(bit8(x, 1) == bit8(y, 1));
    assert(bit8(x, 2) == bit8(y, 2));
    assert(bit8(x, 3) == bit8(y, 3));
    assert(bit8(x, 4) == bit8(y, 4));
    assert(bit8(x, 5) == bit8(y, 5));
    assert(bit8(x, 6) == bit8(y, 6));
    assert(bit8(x, 7) == bit8(y, 7));
    assert(x == y) by (bit_vector)
        requires
            ((x >> 0) & 1) as u64 == ((y >> 0) & 1) as u64,
            ((x >> 1) & 1) as u64 == ((y >> 1) & 1) as u64,
            ((x >> 2) & 1) as u64 == ((y >> 2) & 1) as u64,
            ((x >> 3) & 1) as u64 == ((y >> 3) & 1) as u64,
            ((x >> 4) & 1) as u64 == ((y >> 4) & 1) as u64,
            ((x >> 5) & 1) as u64 == ((y >> 5) & 1) as u64,
            ((x >> 6) & 1) as u64 == ((y >> 6) & 1) as u64,
            ((x >> 7) & 1) as u64 == ((y >> 7) & 1) as u64,
    ;
}

/// Lane `l` of the circuit's planes: the S-box of the byte its inputs' lane holds, without the constant.
#[verifier::spinoff_prover]
proof fn lemma_lane_byte(p: Seq<u64>, q: Seq<u64>, l: u64, x: u8, y: u8)
    requires
        p.len() == 8,
        q.len() == 8,
        (q[7], q[6], q[5], q[4], q[3], q[2], q[1], q[0]) == circuit(p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]),
        forall|i: u64| i < 8 ==> #[trigger] bt(p[i as int], l) == bit8(x, i as u8),
        forall|i: u64| i < 8 ==> #[trigger] bit8(y, i as u8) == bt(q[i as int], l),
    ensures
        y ^ 0x63 == sbox(x),
{
    hide(sbox);
    hide(circuit);
    hide(bt);
    hide(bit8);
    lemma_circuit_lane(p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0], l);
    lemma_lane(x);
    let z = sbox(x) ^ 0x63;
    assert(bt(p[0u64 as int], l) == bit8(x, 0u64 as u8));
    assert(bit8(y, 0u64 as u8) == bt(q[0u64 as int], l));
    assert(bt(p[1u64 as int], l) == bit8(x, 1u64 as u8));
    assert(bit8(y, 1u64 as u8) == bt(q[1u64 as int], l));
    assert(bt(p[2u64 as int], l) == bit8(x, 2u64 as u8));
    assert(bit8(y, 2u64 as u8) == bt(q[2u64 as int], l));
    assert(bt(p[3u64 as int], l) == bit8(x, 3u64 as u8));
    assert(bit8(y, 3u64 as u8) == bt(q[3u64 as int], l));
    assert(bt(p[4u64 as int], l) == bit8(x, 4u64 as u8));
    assert(bit8(y, 4u64 as u8) == bt(q[4u64 as int], l));
    assert(bt(p[5u64 as int], l) == bit8(x, 5u64 as u8));
    assert(bit8(y, 5u64 as u8) == bt(q[5u64 as int], l));
    assert(bt(p[6u64 as int], l) == bit8(x, 6u64 as u8));
    assert(bit8(y, 6u64 as u8) == bt(q[6u64 as int], l));
    assert(bt(p[7u64 as int], l) == bit8(x, 7u64 as u8));
    assert(bit8(y, 7u64 as u8) == bt(q[7u64 as int], l));
    assert forall|k: u8| k < 8 implies #[trigger] bit8(y, k) == bit8(z, k) by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7);
    }
    lemma_bits_eq(y, z);
    let s = sbox(x);
    assert((s ^ 0x63) ^ 0x63 == s) by (bit_vector);
}

/// The constant 0x63 put into every byte.
proof fn lemma_unmask(e: u64, c: u64)
    requires
        c == e ^ 0x6363_6363_6363_6363,
    ensures
        c as u8 == by8(e, 0) ^ 0x63,
        (c >> 8) as u8 == by8(e, 1) ^ 0x63,
        (c >> 16) as u8 == by8(e, 2) ^ 0x63,
        (c >> 24) as u8 == by8(e, 3) ^ 0x63,
        (c >> 32) as u8 == by8(e, 4) ^ 0x63,
        (c >> 40) as u8 == by8(e, 5) ^ 0x63,
        (c >> 48) as u8 == by8(e, 6) ^ 0x63,
        (c >> 56) as u8 == by8(e, 7) ^ 0x63,
{
    assert((c >> 0) as u8 == (((e >> 0) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 8) as u8 == (((e >> 8) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 16) as u8 == (((e >> 16) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 24) as u8 == (((e >> 24) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 32) as u8 == (((e >> 32) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 40) as u8 == (((e >> 40) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 48) as u8 == (((e >> 48) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert((c >> 56) as u8 == (((e >> 56) & 0xff) as u8) ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
    assert(c as u8 == ((e >> 0) & 0xff) as u8 ^ 0x63) by (bit_vector)
        requires
            c == e ^ 0x6363_6363_6363_6363,
    ;
}

/// The planes' lanes from `8 h` on, back to a word of bytes.
#[ct::secret(q)] #[ct::public(h)]
fn unplane(q: &[u64; 8], h: u64) -> (r: u64)
    requires
        h < 2,
    ensures
        forall|i: u64, j: u64| i < 8 && j < 8 ==> #[trigger] bit8(by8(r, j), i as u8) == bt(q@[i as int], (8 * h + j) as u64),
{
    let k = 8 * h;
    let b0 = ((q[0] >> k) & 0xff) as u8;
    let b1 = ((q[1] >> k) & 0xff) as u8;
    let b2 = ((q[2] >> k) & 0xff) as u8;
    let b3 = ((q[3] >> k) & 0xff) as u8;
    let b4 = ((q[4] >> k) & 0xff) as u8;
    let b5 = ((q[5] >> k) & 0xff) as u8;
    let b6 = ((q[6] >> k) & 0xff) as u8;
    let b7 = ((q[7] >> k) & 0xff) as u8;
    let w = pack(b0, b1, b2, b3, b4, b5, b6, b7);
    let r = transpose(w);
    proof {
        assert forall|i: u64, j: u64| i < 8 && j < 8 implies #[trigger] bit8(by8(r, j), i as u8) == bt(q@[i as int], (8 * h + j) as u64) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
            assert(bit8(by8(r, j), i as u8) == bit8(by8(w, i), j as u8));
            let v = q@[i as int];
            let m = (8 * h + j) as u64;
            assert((((((v >> k) & 0xff) as u8) >> (j as u8)) & 1) as u64 == (v >> m) & 1) by (bit_vector)
                requires
                    k <= 8,
                    j < 8,
                    m == k + j,
            ;
        }
    }
    r
}

/// The eight lanes of one word: each of its bytes comes out as its S-box without the constant.
#[verifier::spinoff_prover]
proof fn lemma_word(p: Seq<u64>, q: Seq<u64>, h: u64, w: u64, t: u64, e: u64)
    requires
        h < 2,
        p.len() == 8,
        q.len() == 8,
        (q[7], q[6], q[5], q[4], q[3], q[2], q[1], q[0]) == circuit(p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]),
        forall|i: u64, j: u64| i < 8 && j < 8 ==> #[trigger] bit8(by8(t, i), j as u8) == bit8(by8(w, j), i as u8),
        forall|i: u64, j: u64| i < 8 && j < 8 ==> bt(p[i as int], (8 * h + j) as u64) == #[trigger] bit8(by8(t, i), j as u8),
        forall|i: u64, j: u64| i < 8 && j < 8 ==> #[trigger] bit8(by8(e, j), i as u8) == bt(q[i as int], (8 * h + j) as u64),
    ensures
        forall|j: u64| j < 8 ==> #[trigger] by8(e, j) ^ 0x63 == sbox(by8(w, j)),
{
    hide(sbox);
    hide(circuit);
    hide(bt);
    hide(bit8);
    hide(by8);
    assert forall|j: u64| j < 8 implies #[trigger] by8(e, j) ^ 0x63 == sbox(by8(w, j)) by {
        let l = (8 * h + j) as u64;
        assert forall|i: u64| i < 8 implies #[trigger] bt(p[i as int], l) == bit8(by8(w, j), i as u8) by {
            assert(bit8(by8(t, i), j as u8) == bit8(by8(w, j), i as u8));
        }
        lemma_lane_byte(p, q, l, by8(w, j), by8(e, j));
    }
}

//= https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf
/// SubBytes' substitution (FIPS 197 §5.1.1) of sixteen bytes.
// Not inlined: scripts/ct-structure.sh reads it as one straight-line function.
#[inline(never)]
#[verifier::spinoff_prover]
#[ct::secret(s)]
pub(crate) fn sbox16(s: &[u8; 16]) -> (r: [u8; 16])
    ensures
        forall|j: int| 0 <= j < 16 ==> #[trigger] r@[j] == sbox(s@[j]),
{
    hide(sbox);
    hide(circuit);
    hide(bt);
    hide(bit8);
    hide(by8);
    let a0 = pack(s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
    let b0 = pack(s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15]);
    let a = transpose(a0);
    let b = transpose(b0);
    let p = [plane(a, b, 0), plane(a, b, 1), plane(a, b, 2), plane(a, b, 3), plane(a, b, 4), plane(a, b, 5), plane(a, b, 6), plane(a, b, 7)];
    let q = circuit_ct(p);
    let e = unplane(&q, 0);
    let f = unplane(&q, 1);
    let c = e ^ 0x6363_6363_6363_6363;
    let d = f ^ 0x6363_6363_6363_6363;
    let r = [
        c as u8, (c >> 8) as u8, (c >> 16) as u8, (c >> 24) as u8, (c >> 32) as u8, (c >> 40) as u8, (c >> 48) as u8, (c >> 56) as u8,
        d as u8, (d >> 8) as u8, (d >> 16) as u8, (d >> 24) as u8, (d >> 32) as u8, (d >> 40) as u8, (d >> 48) as u8, (d >> 56) as u8,
    ];
    proof {
        lemma_unmask(e, c);
        lemma_unmask(f, d);
        lemma_word(p@, q@, 0, a0, a, e);
        lemma_word(p@, q@, 1, b0, b, f);
        assert(by8(a0, 0) == s@[0] && by8(b0, 0) == s@[8]);
        assert(r@[0] == by8(e, 0) ^ 0x63 && r@[8] == by8(f, 0) ^ 0x63);
        assert(by8(a0, 1) == s@[1] && by8(b0, 1) == s@[9]);
        assert(r@[1] == by8(e, 1) ^ 0x63 && r@[9] == by8(f, 1) ^ 0x63);
        assert(by8(a0, 2) == s@[2] && by8(b0, 2) == s@[10]);
        assert(r@[2] == by8(e, 2) ^ 0x63 && r@[10] == by8(f, 2) ^ 0x63);
        assert(by8(a0, 3) == s@[3] && by8(b0, 3) == s@[11]);
        assert(r@[3] == by8(e, 3) ^ 0x63 && r@[11] == by8(f, 3) ^ 0x63);
        assert(by8(a0, 4) == s@[4] && by8(b0, 4) == s@[12]);
        assert(r@[4] == by8(e, 4) ^ 0x63 && r@[12] == by8(f, 4) ^ 0x63);
        assert(by8(a0, 5) == s@[5] && by8(b0, 5) == s@[13]);
        assert(r@[5] == by8(e, 5) ^ 0x63 && r@[13] == by8(f, 5) ^ 0x63);
        assert(by8(a0, 6) == s@[6] && by8(b0, 6) == s@[14]);
        assert(r@[6] == by8(e, 6) ^ 0x63 && r@[14] == by8(f, 6) ^ 0x63);
        assert(by8(a0, 7) == s@[7] && by8(b0, 7) == s@[15]);
        assert(r@[7] == by8(e, 7) ^ 0x63 && r@[15] == by8(f, 7) ^ 0x63);
    }
    r
}

} // verus!
