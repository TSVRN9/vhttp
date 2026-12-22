//! RFC 4648 §4 base64, strict: the standard alphabet; a length that is a multiple of 4 (§4: the data is padded to a
//! multiple of four characters); `=` only at the end of the last group, one or two of them (§3.2); the pad bits of the
//! last group zero (§3.5, the canonical form). The empty input decodes to the empty string. Total and O(d).
use crate::load::dershape::sel64;
use vstd::prelude::*;

verus! {

/// The 6-bit value of the alphabet character `c` (RFC 4648 Table 1), or `None`.
pub open spec fn spec_val(c: u8) -> Option<int> {
    if 65 <= c <= 90 {
        Some(c as int - 65)
    } else if 97 <= c <= 122 {
        Some(c as int - 71)
    } else if 48 <= c <= 57 {
        Some(c as int + 4)
    } else if c == 43 {
        Some(62)
    } else if c == 47 {
        Some(63)
    } else {
        None
    }
}

/// The three octets of a group of four alphabet characters (§4: 6+6+6+6 bits are 8+8+8).
pub open spec fn spec_full(v0: int, v1: int, v2: int, v3: int) -> Seq<u8> {
    seq![(v0 * 4 + v1 / 16) as u8, (v1 % 16 * 16 + v2 / 4) as u8, (v2 % 4 * 64 + v3) as u8]
}

/// The octets of the last group `c0 c1 c2 c3` (§4: `xx==` gives one octet, `xxx=` two, `xxxx` three; §3.5: the bits
/// the final quantum does not use are zero).
pub open spec fn spec_last(c0: u8, c1: u8, c2: u8, c3: u8) -> Option<Seq<u8>> {
    match (spec_val(c0), spec_val(c1), spec_val(c2), spec_val(c3)) {
        (Some(v0), Some(v1), Some(v2), Some(v3)) => Some(spec_full(v0, v1, v2, v3)),
        (Some(v0), Some(v1), Some(v2), None) => if c3 == 61 && v2 % 4 == 0 {
            Some(spec_full(v0, v1, v2, 0).take(2))
        } else {
            None
        },
        (Some(v0), Some(v1), None, None) => if c2 == 61 && c3 == 61 && v1 % 16 == 0 {
            Some(spec_full(v0, v1, 0, 0).take(1))
        } else {
            None
        },
        _ => None,
    }
}

/// The groups of `s` from `i` on (a multiple of 4), after the octets `acc`. A group before the last takes no `=`.
pub open spec fn spec_b64_from(s: Seq<u8>, i: int, acc: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len() - i,
{
    if i < 0 || i + 4 > s.len() {
        if i == s.len() {
            Some(acc)
        } else {
            None
        }
    } else if i + 4 < s.len() {
        match (spec_val(s[i]), spec_val(s[i + 1]), spec_val(s[i + 2]), spec_val(s[i + 3])) {
            (Some(v0), Some(v1), Some(v2), Some(v3)) => spec_b64_from(s, i + 4, acc + spec_full(v0, v1, v2, v3)),
            _ => None,
        }
    } else {
        match spec_last(s[i], s[i + 1], s[i + 2], s[i + 3]) {
            Some(g) => Some(acc + g),
            None => None,
        }
    }
}

/// RFC 4648 §4 decoding of `s`.
pub open spec fn spec_b64(s: Seq<u8>) -> Option<Seq<u8>> {
    if s.len() % 4 != 0 {
        None
    } else {
        spec_b64_from(s, 0, Seq::empty())
    }
}

/// `spec_val`.
pub fn val(c: u8) -> (r: Option<u8>)
    ensures
        match r {
            None => spec_val(c) is None,
            Some(v) => spec_val(c) == Some(v as int) && v < 64,
        },
{
    if 65 <= c && c <= 90 {
        Some(c - 65)
    } else if 97 <= c && c <= 122 {
        Some(c - 71)
    } else if 48 <= c && c <= 57 {
        Some(c + 4)
    } else if c == 43 {
        Some(62)
    } else if c == 47 {
        Some(63)
    } else {
        None
    }
}

/// `spec_val`, or 0 for a character outside the alphabet (`=` among them).
pub open spec fn spec_vz(c: u8) -> int {
    match spec_val(c) {
        Some(v) => v,
        None => 0,
    }
}

/// The `=` count the last group of `s` declares (§3.2, §4): 2 for `xx==`, 1 for `xxx=`, else 0.
pub open spec fn spec_np(s: Seq<u8>) -> nat {
    if s.len() < 4 || s[s.len() - 1] != 61 {
        0
    } else if s[s.len() - 2] == 61 {
        2
    } else {
        1
    }
}

/// A group `c0 c1 c2 c3` with `np` pads is well formed: the alphabet before the pads, `=` at them, and the bits the
/// final quantum does not use zero (§3.5).
pub open spec fn spec_qok(c0: u8, c1: u8, c2: u8, c3: u8, np: nat) -> bool {
    &&& spec_val(c0) is Some
    &&& spec_val(c1) is Some
    &&& if np >= 2 {
        c2 == 61
    } else {
        spec_val(c2) is Some
    }
    &&& if np >= 1 {
        c3 == 61
    } else {
        spec_val(c3) is Some
    }
    &&& np == 1 ==> spec_vz(c2) % 4 == 0
    &&& np == 2 ==> spec_vz(c1) % 16 == 0
}

/// The pads of group `g`: `np` for the last group, none before it.
pub open spec fn spec_gnp(s: Seq<u8>, g: int, np: nat) -> nat {
    if 4 * g + 4 == s.len() {
        np
    } else {
        0
    }
}

/// Groups `0..n` of `s` are well formed, the last with `np` pads.
pub open spec fn spec_ok_upto(s: Seq<u8>, n: int, np: nat) -> bool {
    forall|g: int|
        0 <= g < n ==> #[trigger] spec_qok(s[4 * g], s[4 * g + 1], s[4 * g + 2], s[4 * g + 3], spec_gnp(s, g, np))
}

/// The octets of groups `0..g`, three a group, each character's value or 0 (`spec_vz`).
pub open spec fn spec_dec(s: Seq<u8>, g: int) -> Seq<u8>
    decreases g,
{
    if g <= 0 {
        Seq::empty()
    } else {
        spec_dec(s, (g - 1) as int) + spec_full(
            spec_vz(s[4 * g - 4]),
            spec_vz(s[4 * g - 3]),
            spec_vz(s[4 * g - 2]),
            spec_vz(s[4 * g - 1]),
        )
    }
}

proof fn lemma_dec_len(s: Seq<u8>, g: int)
    requires
        g >= 0,
    ensures
        spec_dec(s, g).len() == 3 * g,
    decreases g,
{
    if g > 0 {
        lemma_dec_len(s, (g - 1) as int);
    }
}

/// `spec_b64_from` at a group boundary `i` after the octets of the groups before it.
proof fn lemma_from(s: Seq<u8>, i: int)
    requires
        s.len() % 4 == 0,
        0 <= i < s.len(),
        i % 4 == 0,
    ensures
        spec_b64_from(s, i, spec_dec(s, (i / 4) as int)) == (if spec_ok_upto(s, (s.len() / 4) as int, spec_np(s)) {
            Some(spec_dec(s, (s.len() / 4) as int).take(s.len() / 4 * 3 - spec_np(s)))
        } else {
            None::<Seq<u8>>
        }) || !spec_ok_upto(s, (i / 4) as int, spec_np(s)),
    decreases s.len() - i,
{
    let n: int = (s.len() / 4) as int;
    let np = spec_np(s);
    let g: int = i / 4;
    let ok = spec_ok_upto(s, (n) as int, np);
    if !spec_ok_upto(s, g, np) {
        return;
    }
    assert(spec_gnp(s, g, np) == if i + 4 == s.len() { np } else { 0 });
    if i + 4 < s.len() {
        let q = spec_qok(s[4 * g], s[4 * g + 1], s[4 * g + 2], s[4 * g + 3], spec_gnp(s, g, np));
        assert(4 * g == i && 4 * (g + 1) == i + 4);
        assert(spec_dec(s, (g + 1) as int) == spec_dec(s, g) + spec_full(
            spec_vz(s[i]),
            spec_vz(s[i + 1]),
            spec_vz(s[i + 2]),
            spec_vz(s[i + 3]),
        ));
        if q {
            assert(spec_ok_upto(s, (g + 1) as int, np)) by {
                assert forall|h: int| 0 <= h < g + 1 implies #[trigger] spec_qok(
                    s[4 * h],
                    s[4 * h + 1],
                    s[4 * h + 2],
                    s[4 * h + 3],
                    spec_gnp(s, h, np),
                ) by {
                    if h < g {
                    }
                }
            }
            lemma_from(s, i + 4);
            assert((i + 4) / 4 == g + 1);
        } else {
            assert(!ok);
        }
    } else {
        assert(g == n - 1);
        lemma_dec_len(s, g);
        let (c0, c1, c2, c3) = (s[i], s[i + 1], s[i + 2], s[i + 3]);
        assert(spec_dec(s, (n) as int) == spec_dec(s, g) + spec_full(spec_vz(c0), spec_vz(c1), spec_vz(c2), spec_vz(c3)));
        let f = spec_full(spec_vz(c0), spec_vz(c1), spec_vz(c2), spec_vz(c3));
        assert(spec_dec(s, (n) as int).take(n * 3 - np) =~= spec_dec(s, g) + f.take(3 - np));
        assert(ok == spec_qok(c0, c1, c2, c3, np)) by {
            if spec_qok(c0, c1, c2, c3, np) {
                assert forall|h: int| 0 <= h < n implies #[trigger] spec_qok(
                    s[4 * h],
                    s[4 * h + 1],
                    s[4 * h + 2],
                    s[4 * h + 3],
                    spec_gnp(s, h, np),
                ) by {
                    if h < g {
                    }
                }
            }
        }
        if spec_val(c3) is Some {
            assert(np == 0);
        } else if spec_val(c2) is Some {
            if c3 == 61 {
                assert(np == 1);
                assert(spec_full(spec_vz(c0), spec_vz(c1), spec_vz(c2), 0) == f);
            }
        } else if c2 == 61 && c3 == 61 {
            assert(np == 2);
            assert(spec_full(spec_vz(c0), spec_vz(c1), 0, 0) == f);
        }
    }
}

/// `spec_b64` as the fixed-length decode and the groups' check (what `b64_dec_into` computes).
pub proof fn lemma_b64_ok(s: Seq<u8>)
    requires
        s.len() % 4 == 0,
    ensures
        spec_b64(s) == (if spec_ok_upto(s, (s.len() / 4) as int, spec_np(s)) {
            Some(spec_dec(s, (s.len() / 4) as int).take(s.len() / 4 * 3 - spec_np(s)))
        } else {
            None::<Seq<u8>>
        }),
{
    if s.len() == 0 {
        assert(spec_dec(s, (0) as int).take(0) =~= Seq::<u8>::empty());
    } else {
        lemma_from(s, 0);
        assert(spec_dec(s, (0) as int) =~= Seq::<u8>::empty());
    }
}

/// The 6-bit value of `c` (0 outside the alphabet) and whether it is in the alphabet: masked range checks, no branch on
/// `c` (BoringSSL's constant-time base64 decoder, `constant_time_in_range` per range).
#[ct::secret(c)]
pub fn val_ct(c: u64) -> (r: (u64, bool))
    requires
        c < 256,
    ensures
        r.1 == (spec_val(c as u8) is Some),
        r.0 as int == spec_vz(c as u8),
        r.0 < 64,
{
    let up = (c >= 65) & (c <= 90);
    let lo = (c >= 97) & (c <= 122);
    let dg = (c >= 48) & (c <= 57);
    let pl = c == 43;
    let sl = c == 47;
    let v = sel64(up, c.wrapping_sub(65), sel64(lo, c.wrapping_sub(71), sel64(dg, c + 4, sel64(pl, 62, sel64(sl, 63, 0)))));
    (v, up | lo | dg | pl | sl)
}

/// One group: its three octets (`spec_full` of the values) and `spec_qok` with `np` pads (public).
#[ct::secret(c0, c1, c2, c3)]
#[ct::public(np)]
fn quad(c0: u64, c1: u64, c2: u64, c3: u64, np: u64) -> (r: (u8, u8, u8, bool))
    requires
        c0 < 256 && c1 < 256 && c2 < 256 && c3 < 256,
        np <= 2,
    ensures
        seq![r.0, r.1, r.2] == spec_full(spec_vz(c0 as u8), spec_vz(c1 as u8), spec_vz(c2 as u8), spec_vz(c3 as u8)),
        r.3 == spec_qok(c0 as u8, c1 as u8, c2 as u8, c3 as u8, np as nat),
{
    let (v0, k0) = val_ct(c0);
    let (v1, k1) = val_ct(c1);
    let (v2, k2) = val_ct(c2);
    let (v3, k3) = val_ct(c3);
    let x = (v0 << 2u64) | (v1 >> 4u64);
    let y = ((v1 & 15) << 4u64) | (v2 >> 2u64);
    let z = ((v2 & 3) << 6u64) | v3;
    proof {
        assert(x == v0 * 4 + v1 / 16 && x < 256) by (bit_vector)
            requires
                v0 < 64 && v1 < 64 && x == (v0 << 2u64) | (v1 >> 4u64),
        ;
        assert(y == v1 % 16 * 16 + v2 / 4 && y < 256) by (bit_vector)
            requires
                v1 < 64 && v2 < 64 && y == ((v1 & 15) << 4u64) | (v2 >> 2u64),
        ;
        assert(z == v2 % 4 * 64 + v3 && z < 256) by (bit_vector)
            requires
                v2 < 64 && v3 < 64 && z == ((v2 & 3) << 6u64) | v3,
        ;
        assert((v2 & 3 == 0) == (v2 % 4 == 0)) by (bit_vector);
        assert((v1 & 15 == 0) == (v1 % 16 == 0)) by (bit_vector);
    }
    let ok = if np == 0 {
        k0 & k1 & k2 & k3
    } else if np == 1 {
        k0 & k1 & k2 & (c3 == 61) & ((v2 & 3) == 0)
    } else {
        k0 & k1 & (c2 == 61) & (c3 == 61) & ((v1 & 15) == 0)
    };
    (x as u8, y as u8, z as u8, ok)
}

/// The `=` count of `s`'s last group (`spec_np`): a CT root (`s` secret); its result is declared public (§3.2: the
/// decoded length mod 3).
#[ct::secret(s)]
#[inline(never)]
pub fn b64_pads(s: &[u8]) -> (r: u64)
    ensures
        r as nat == spec_np(s@),
{
    let n = s.len();
    if n < 4 {
        return 0;
    }
    let e3 = s[n - 1] == 61;
    let e2 = s[n - 2] == 61;
    (e3 as u64) + ((e3 & e2) as u64)
}

// One quad of b64_dec_into's loop: the verdict and the output extend by it (split out for the rlimit).
proof fn lemma_b64_step(sv: Seq<u8>, i: usize, np: u64, npg: u64, last: bool, q: bool, old_out: Seq<u8>, out: Seq<u8>, xyz: Seq<u8>)
    requires
        sv.len() % 4 == 0,
        i % 4 == 0,
        i + 4 <= sv.len(),
        last == (i + 4 == sv.len()),
        np <= 2,
        npg == if last { np } else { 0 },
        q == spec_qok(sv[i as int], sv[i + 1], sv[i + 2], sv[i + 3], npg as nat),
        old_out == spec_dec(sv, (i / 4) as int),
        xyz == spec_full(spec_vz(sv[i as int]), spec_vz(sv[i + 1]), spec_vz(sv[i + 2]), spec_vz(sv[i + 3])),
        out == old_out + xyz.take(if last { 3 - np as int } else { 3 }),
    ensures
        spec_ok_upto(sv, (i / 4 + 1) as int, np as nat) == (spec_ok_upto(sv, (i / 4) as int, np as nat) && q),
        last ==> out =~= spec_dec(sv, (i / 4 + 1) as int).take(sv.len() / 4 * 3 - np),
        !last ==> out =~= spec_dec(sv, (i / 4 + 1) as int),
{
    let g: int = (i / 4) as int;
    assert(4 * g == i);
    assert(npg as nat == spec_gnp(sv, g, np as nat));
    assert(spec_ok_upto(sv, (g + 1) as int, np as nat) == (spec_ok_upto(sv, g, np as nat) && q)) by {
        if spec_ok_upto(sv, g, np as nat) && q {
            assert forall|h: int| 0 <= h < g + 1 implies #[trigger] spec_qok(
                sv[4 * h],
                sv[4 * h + 1],
                sv[4 * h + 2],
                sv[4 * h + 3],
                spec_gnp(sv, h, np as nat),
            ) by {
                if h < g {
                }
            }
        }
    }
    let f = spec_full(spec_vz(sv[i as int]), spec_vz(sv[i + 1]), spec_vz(sv[i + 2]), spec_vz(sv[i + 3]));
    assert(spec_dec(sv, (g + 1) as int) == old_out + f);
    lemma_dec_len(sv, g);
}

/// Where `b64_dec_into`'s group at `i` writes: three octets before the last group, `3 - np` at it, all inside the output.
proof fn lemma_b64_idx(i: int, len: int, np: int)
    requires
        0 <= i,
        i % 4 == 0,
        len % 4 == 0,
        i + 4 <= len,
        0 <= np <= 2,
    ensures
        (i + 4) / 4 * 3 == i / 4 * 3 + 3,
        i + 4 == len ==> i / 4 * 3 + 3 - np == len / 4 * 3 - np,
        i + 4 < len ==> i / 4 * 3 + 3 < len / 4 * 3 - np,
{
    assert(i == 4 * (i / 4));
    assert(len == 4 * (len / 4));
    assert((i + 4) / 4 == i / 4 + 1);
}

/// `x`, `y`, `z`'s first `cnt` at `out[j..]`, the rest of `out` unchanged (`cnt` public).
#[ct::secret(out, x, y, z)]
#[ct::public(j, cnt)]
fn put3(out: &mut [u8], j: usize, x: u8, y: u8, z: u8, cnt: usize)
    requires
        1 <= cnt <= 3,
        j + cnt <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.take(j + cnt) == old(out)@.take(j as int) + seq![x, y, z].take(cnt as int),
{
    out[j] = x;
    if cnt >= 2 {
        out[j + 1] = y;
    }
    if cnt >= 3 {
        out[j + 2] = z;
    }
    assert(out@.take(j + cnt) =~= old(out)@.take(j as int) + seq![x, y, z].take(cnt as int));
}

/// The decode of `s` with `np` pads (public) into `out`, sized to it: the octets of every group, the last group's pads
/// dropped, and whether every group is well formed (`spec_ok_upto`). A CT root (`s` secret; CTASM-R17, no allocation):
/// fixed work per group, the checks masked and accumulated in the returned bit.
#[ct::secret(s, out)]
#[ct::public(np)]
#[inline(never)]
pub fn b64_dec_into(s: &[u8], np: u64, out: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        s@.len() % 4 == 0,
        np <= 2,
        s@.len() == 0 ==> np == 0,
        old(out)@.len() == s@.len() / 4 * 3 - np,
    ensures
        r.0 == spec_ok_upto(s@, (s@.len() / 4) as int, np as nat),
        final(out)@ == spec_dec(s@, (s@.len() / 4) as int).take(s@.len() / 4 * 3 - np),
        r.1@ == s@.len() / 4,
{
    let ghost mut work: nat = 0;
    let len = s.len();
    let mut ok = true;
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(spec_dec(s@, (0) as int) =~= Seq::<u8>::empty());
        assert(out@.take(0) =~= Seq::<u8>::empty());
    }
    while i < len
        invariant
            len == s@.len(),
            len % 4 == 0,
            i % 4 == 0,
            i <= len,
            np <= 2,
            len == 0 ==> np == 0,
            out@.len() == len / 4 * 3 - np,
            i < len ==> j == i / 4 * 3,
            i < len ==> out@.take(j as int) == spec_dec(s@, (i / 4) as int),
            i == len ==> out@ == spec_dec(s@, (len / 4) as int).take(len / 4 * 3 - np),
            ok == spec_ok_upto(s@, (i / 4) as int, np as nat),
            work == i / 4,
        decreases len - i,
    {
        let last = i + 4 == len;
        let npg = if last {
            np
        } else {
            0
        };
        let (x, y, z, q) = quad(s[i] as u64, s[i + 1] as u64, s[i + 2] as u64, s[i + 3] as u64, npg);
        let ghost old_out = out@.take(j as int);
        let cnt: usize = if last {
            3 - np as usize
        } else {
            3
        };
        proof {
            lemma_b64_idx(i as int, len as int, np as int);
        }
        put3(out, j, x, y, z, cnt);
        proof {
            lemma_b64_step(s@, i, np, npg, last, q, old_out, out@.take(j + cnt), seq![x, y, z]);
            if last {
                assert(out@ =~= out@.take(j + cnt));
            }
            work = work + 1;
        }
        ok = ok & q;
        i += 4;
        j += 3;
    }
    proof {
        if len == 0 {
            assert(out@ =~= spec_dec(s@, (0) as int).take(0));
        }
    }
    (ok, Ghost(work))
}

/// `spec_b64` (RFC 4648 §4), of cost at most one unit per input octet. Its two CT roots read the characters, which may
/// be secret: `b64_pads` (the pad count, declared public) and `b64_dec_into` (into a buffer of the public decoded
/// length); the branch on `b64_dec_into`'s bit is the accept bit.
pub fn b64(s: &[u8]) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    ensures
        match r.0 {
            None => spec_b64(s@) is None,
            Some(v) => spec_b64(s@) == Some(v@),
        },
        match r.0 {
            None => true,
            Some(v) => v@.len() <= s@.len(),
        },
        r.1@ <= s@.len(),
{
    let ghost mut work: nat = 0;
    if s.len() % 4 != 0 {
        return (None, Ghost(work));
    }
    let np = b64_pads(s);
    let mut out: Vec<u8> = vec![0u8; s.len() / 4 * 3 - np as usize];
    let (ok, Ghost(c)) = b64_dec_into(s, np, out.as_mut_slice());
    proof {
        lemma_b64_ok(s@);
        lemma_dec_len(s@, (s@.len() / 4) as int);
        work = work + c;
    }
    if ok {
        (Some(out), Ghost(work))
    } else {
        // what was decoded before the refusal may be a key's (tr-43)
        let n = out.len();
        let Ghost(wz) = byteq::wipe::wipe_prefix(&mut out, n);
        assert(out@ == byteq::wipe::zeroed(n as nat));
        (None, Ghost(work + wz))
    }
}

} // verus!
