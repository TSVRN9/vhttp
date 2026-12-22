//! The DER shape of a secret DER string: one left-to-right pass, a CT root whose work depends only on
//! the input's length (`der_shape`), that keeps what the loader's DER parse branches on and zeroes the rest. The key
//! file's parse (`pkcs8`) and the RSA key certificate's (`pratt::key_cert`) read the shape, which is declared public, and
//! touch the secret octets only through their fill roots (copies at the shape's positions).
//!
//! `spec_shape(b)` is `b` with each octet kept or replaced by what the pass sees it as (X.690 §8.1, §10.1):
//! - a tag octet, a length octet (the first and the 1 to 3 that follow `0x81`..`0x83`): kept;
//! - the content of an OBJECT IDENTIFIER (tag 6) or NULL (tag 5): kept (algorithm identifiers, public);
//! - an INTEGER's (tag 2) first content octet: its class (0 for 0, `0x80` for `0x80` or more, else 1); its second: its
//!   top bit when the first is 0, else 0 (exactly what `der::spec_uint` reads: minimality and sign);
//! - every other octet: 0 (INTEGER magnitudes, OCTET and BIT STRING contents, anything the pass cannot tokenize).
//! The pass enters a constructed element (tag bit 6) and an OCTET STRING directly inside the outermost element (PKCS#8's
//! `privateKey`), at most `DMAX` deep; a stack of the open elements' ends (clamped to the enclosing end) resynchronizes it
//! at each end, so a malformed element only hides the rest of its own container. For a key whose algorithm the loader
//! does not support, the `privateKey` content is tokenized whatever it holds: its octets may show as tags and lengths, on
//! the KeyAlgorithm reject path only.
use crate::load::der::*;
use vstd::prelude::*;

verus! {

/// The stack's slots: the nesting the loader's formats use is 5 (the certificate's factor INTEGERs).
pub const DMAX: u64 = 8;

/// The longest DER string any parse of the loader accepts: one element of a 3-octet length (2^24 - 1) and its 5 header
/// octets (`der::spec_tlv`).
pub const MAX_DER: u64 = 0x100_0004;

/// The pass's state at a position. `mode`: 0 at a tag, 1 at the first length octet, 2 in the long-form length (`k` octets
/// left, `n` the value so far), 3 in a primitive's content (`n` octets left, `k` the offset, `h0` the first octet), 4 in
/// an untokenizable stretch. `ends`: the open elements' ends, innermost last.
pub struct TSt {
    pub mode: nat,
    pub tag: u8,
    pub n: nat,
    pub k: nat,
    pub h0: u8,
    pub ends: Seq<nat>,
}

pub open spec fn init_st() -> TSt {
    TSt { mode: 0, tag: 0, n: 0, k: 0, h0: 0, ends: Seq::empty() }
}

/// The innermost open end, or the input's end.
pub open spec fn top_end(ends: Seq<nat>, len: nat) -> nat {
    if ends.len() == 0 {
        len
    } else {
        ends.last()
    }
}

/// The pass enters the element of tag `tag` at depth `d`.
pub open spec fn desc(tag: u8, d: nat) -> bool {
    ((tag & 0x20) != 0 || (tag == 4 && d == 1)) && d < DMAX
}

/// After a header whose content is `nn` octets from `s`.
pub open spec fn after_hdr(st: TSt, nn: nat, s: nat, len: nat) -> TSt {
    let e = s + nn;
    let top = top_end(st.ends, len);
    if desc(st.tag, st.ends.len()) {
        TSt {
            mode: 0,
            ends: st.ends.push(
                if e < top {
                    e
                } else {
                    top
                },
            ),
            ..st
        }
    } else if nn == 0 {
        TSt { mode: 0, ..st }
    } else {
        TSt { mode: 3, n: nn, k: 0, ..st }
    }
}

/// An INTEGER's first content octet, as the shape keeps it.
pub open spec fn iclass(x: u8) -> u8 {
    if x == 0 {
        0
    } else if x >= 0x80 {
        0x80
    } else {
        1
    }
}

/// A primitive's content octet at offset `k`, as the shape keeps it.
pub open spec fn cls(tag: u8, k: nat, h0: u8, x: u8) -> u8 {
    if tag == 6 || tag == 5 {
        x
    } else if tag == 2 {
        if k == 0 {
            iclass(x)
        } else if k == 1 && h0 == 0 {
            x & 0x80
        } else {
            0
        }
    } else {
        0
    }
}

/// The shape's octet for `x` read in state `st`.
pub open spec fn out_of(st: TSt, x: u8) -> u8 {
    if st.mode <= 2 {
        x
    } else if st.mode == 3 {
        cls(st.tag, st.k, st.h0, x)
    } else {
        0
    }
}

/// The state after reading `x` at position `p`, before the ends at `p + 1` close.
pub open spec fn adv(st: TSt, x: u8, p: nat, len: nat) -> TSt {
    if st.mode == 0 {
        if x & 0x1f == 0x1f {
            TSt { mode: 4, ..st }
        } else {
            TSt { mode: 1, tag: x, ..st }
        }
    } else if st.mode == 1 {
        if x < 0x80 {
            after_hdr(st, x as nat, p + 1, len)
        } else if 0x81 <= x <= 0x83 {
            TSt { mode: 2, k: (x - 0x80) as nat, n: 0, ..st }
        } else {
            TSt { mode: 4, ..st }
        }
    } else if st.mode == 2 {
        let n2: nat = st.n * 256 + x as nat;
        if st.k <= 1 {
            after_hdr(st, n2, p + 1, len)
        } else {
            TSt { k: (st.k - 1) as nat, n: n2, ..st }
        }
    } else if st.mode == 3 {
        let h: u8 = if st.k == 0 {
            x
        } else {
            st.h0
        };
        if st.n <= 1 {
            TSt { mode: 0, h0: h, ..st }
        } else {
            TSt { n: (st.n - 1) as nat, k: st.k + 1, h0: h, ..st }
        }
    } else {
        st
    }
}

/// Every open element ending at `q` closes; the pass is then at a tag.
pub open spec fn pops(st: TSt, q: nat) -> TSt
    decreases st.ends.len(),
{
    if st.ends.len() > 0 && st.ends.last() == q {
        pops(TSt { mode: 0, ends: st.ends.drop_last(), ..st }, q)
    } else {
        st
    }
}

pub open spec fn tstep(st: TSt, x: u8, p: nat, len: nat) -> TSt {
    pops(adv(st, x, p, len), p + 1)
}

/// The state at position `p` of `b`.
#[verifier::opaque]
pub open spec fn tstate(b: Seq<u8>, p: nat) -> TSt
    decreases p,
{
    if p == 0 || p > b.len() {
        init_st()
    } else {
        tstep(tstate(b, (p - 1) as nat), b[p - 1], (p - 1) as nat, b.len())
    }
}

/// The shape of `b`.
pub open spec fn spec_shape(b: Seq<u8>) -> Seq<u8> {
    Seq::new(b.len(), |p: int| out_of(tstate(b, p as nat), b[p]))
}

pub proof fn lemma_tstate_step(b: Seq<u8>, p: nat)
    requires
        p < b.len(),
    ensures
        tstate(b, p + 1) == tstep(tstate(b, p), b[p as int], p, b.len()),
{
    reveal_with_fuel(tstate, 2);
}

pub proof fn lemma_tstate_zero(b: Seq<u8>)
    ensures
        tstate(b, 0) == init_st(),
{
    reveal_with_fuel(tstate, 1);
}

// =====================================================================================================================
// The pass (exec): every update a masked select, so its work depends only on the input's length
// =====================================================================================================================

pub struct Tok {
    pub mode: u64,
    pub tag: u64,
    pub n: u64,
    pub k: u64,
    pub h0: u64,
    pub depth: u64,
    pub ends: [u64; 8],
}

impl Tok {
    pub open spec fn st(&self) -> TSt {
        TSt {
            mode: self.mode as nat,
            tag: self.tag as u8,
            n: self.n as nat,
            k: self.k as nat,
            h0: self.h0 as u8,
            ends: Seq::new(self.depth as nat, |j: int| self.ends[j] as nat),
        }
    }

    /// The bounds the pass keeps (`len` the input's length).
    pub open spec fn inv(&self, len: nat) -> bool {
        &&& self.mode <= 4
        &&& self.tag < 256
        &&& self.h0 < 256
        &&& self.n < 0x100_0000
        &&& self.k < 0x100_0000
        &&& self.depth <= 8
        &&& forall|j: int| 0 <= j < self.depth ==> self.ends[j] <= len
        &&& self.mode == 2 ==> (self.k == 3 && self.n == 0) || (self.k == 2 && self.n < 0x100) || (self.k == 1
            && self.n < 0x1_0000)
        &&& self.mode == 3 ==> 1 <= self.n && self.k + self.n < 0x100_0000
    }
}

/// All ones for true, zero for false. Not inlined, as crypto's `ct_mask` and `big::mask8`.
#[inline(never)]
#[ct::secret(c)]
pub fn mask64(c: bool) -> (r: u64)
    ensures
        r == (if c {
            0xffff_ffff_ffff_ffffu64
        } else {
            0u64
        }),
{
    0u64.wrapping_sub(c as u64)
}

/// `a` if `c`, else `b`, without a branch.
#[ct::secret(c, a, b)]
pub fn sel64(c: bool, a: u64, b: u64) -> (r: u64)
    ensures
        r == (if c {
            a
        } else {
            b
        }),
{
    let m = mask64(c);
    proof {
        assert((a & 0xffff_ffff_ffff_ffffu64) | (b & !0xffff_ffff_ffff_ffffu64) == a) by (bit_vector);
        assert((a & 0u64) | (b & !0u64) == b) by (bit_vector);
    }
    (a & m) | (b & !m)
}


/// The innermost open end, or `len` (a masked read of every slot).
#[ct::secret(t)]
#[ct::public(len)]
fn tok_top(t: &Tok, len: u64) -> (r: (u64, Ghost<nat>))
    requires
        t.depth <= 8,
    ensures
        r.0 as nat == top_end(t.st().ends, len as nat),
        r.1@ == 8,
{
    let ghost mut work: nat = 0;
    let mut acc: u64 = 0;
    let mut j: usize = 0;
    while j < 8
        invariant
            j <= 8,
            work == j,
            t.depth <= 8,
            acc == (if 1 <= t.depth <= j {
                t.ends[t.depth - 1]
            } else {
                0
            }),
        decreases 8 - j,
    {
        proof {
            work = work + 1;
        }
        let hit = (j as u64) + 1 == t.depth;
        let m = mask64(hit);
        let x = t.ends[j];
        proof {
            assert(x & 0xffff_ffff_ffff_ffffu64 == x) by (bit_vector);
            assert(x & 0u64 == 0u64) by (bit_vector);
            assert(0u64 | x == x) by (bit_vector);
            assert(acc | 0u64 == acc) by (bit_vector);
        }
        acc = acc | (x & m);
        j += 1;
    }
    (sel64(t.depth == 0, len, acc), Ghost(work))
}

/// `iclass` and `cls` on the octet `x < 256` as a u64.
proof fn lemma_bits(x: u64)
    requires
        x < 256,
    ensures
        (x & 0x80) == ((x as u8) & 0x80u8) as u64,
        (x & 0x1f) == ((x as u8) & 0x1fu8) as u64,
        (x & 0x20) == ((x as u8) & 0x20u8) as u64,
        (x & 0x7f) == (x as u8) as u64 - 0x80 || x < 0x80,
        x < 0x80 || x > 0x83 || (x & 0x7f) == x - 0x80,
{
    assert((x & 0x80) == ((x as u8) & 0x80u8) as u64) by (bit_vector)
        requires
            x < 256,
    ;
    assert((x & 0x1f) == ((x as u8) & 0x1fu8) as u64) by (bit_vector)
        requires
            x < 256,
    ;
    assert((x & 0x20) == ((x as u8) & 0x20u8) as u64) by (bit_vector)
        requires
            x < 256,
    ;
    assert(x < 0x80 || (x & 0x7f) == x - 0x80) by (bit_vector)
        requires
            x < 256,
    ;
}

/// The shape's octet for `x` in the pass's state (`out_of`).
#[ct::secret(t, x)]
fn tok_out(t: &Tok, x: u64) -> (r: u64)
    requires
        x < 256,
        t.tag < 256,
        t.h0 < 256,
    ensures
        r == out_of(t.st(), x as u8) as u64,
{
    proof {
        lemma_bits(x);
    }
    let ic = sel64(x == 0, 0, sel64(x >= 0x80, 0x80, 1));
    let second = sel64((t.k == 1) & (t.h0 == 0), x & 0x80, 0);
    let icls = sel64(t.k == 0, ic, second);
    let c = sel64((t.tag == 6) | (t.tag == 5), x, sel64(t.tag == 2, icls, 0));
    sel64(t.mode <= 2, x, sel64(t.mode == 3, c, 0))
}

/// Pushes `v` if `push`.
#[ct::secret(t, push, v)]
fn tok_push(t: &mut Tok, push: bool, v: u64) -> (w: Ghost<nat>)
    requires
        old(t).depth <= 8,
        push ==> old(t).depth < 8,
    ensures
        w@ == 8,
        final(t).mode == old(t).mode && final(t).tag == old(t).tag && final(t).n == old(t).n && final(t).k == old(
            t,
        ).k && final(t).h0 == old(t).h0,
        final(t).depth == old(t).depth + (if push {
            1u64
        } else {
            0u64
        }),
        final(t).st().ends == (if push {
            old(t).st().ends.push(v as nat)
        } else {
            old(t).st().ends
        }),
        forall|j: int| 0 <= j < old(t).depth ==> final(t).ends[j] == old(t).ends[j],
        push ==> final(t).ends[old(t).depth as int] == v,
{
    let ghost mut work: nat = 0;
    let d = t.depth;
    let ghost e0 = t.ends;
    let mut j: usize = 0;
    while j < 8
        invariant
            j <= 8,
            work == j,
            d == old(t).depth,
            d <= 8,
            push ==> d < 8,
            t.mode == old(t).mode && t.tag == old(t).tag && t.n == old(t).n && t.k == old(t).k && t.h0 == old(t).h0,
            t.depth == d,
            e0 == old(t).ends,
            forall|i: int| 0 <= i < 8 ==> t.ends[i] == (if i < j && push && i == d {
                v
            } else {
                e0[i]
            }),
        decreases 8 - j,
    {
        proof {
            work = work + 1;
        }
        let hit = push & ((j as u64) == d);
        let y = sel64(hit, v, t.ends[j]);
        t.ends[j] = y;
        j += 1;
    }
    t.depth = d + (push as u64);
    proof {
        if push {
            assert(t.st().ends =~= old(t).st().ends.push(v as nat));
        } else {
            assert(t.st().ends =~= old(t).st().ends);
        }
    }
    Ghost(work)
}

/// How many ends `pops` keeps.
pub open spec fn pd(s: Seq<nat>, q: nat) -> nat
    decreases s.len(),
{
    if s.len() > 0 && s.last() == q {
        pd(s.drop_last(), q)
    } else {
        s.len()
    }
}

proof fn lemma_pd(s: Seq<nat>, q: nat)
    ensures
        pd(s, q) <= s.len(),
        forall|m: int| pd(s, q) <= m < s.len() ==> s[m] == q,
        pd(s, q) == 0 || s[pd(s, q) - 1] != q,
    decreases s.len(),
{
    if s.len() > 0 && s.last() == q {
        let s2 = s.drop_last();
        lemma_pd(s2, q);
        assert forall|m: int| pd(s, q) <= m < s.len() implies s[m] == q by {
            if m < s2.len() {
                assert(s2[m] == s[m]);
            }
        }
        if pd(s, q) > 0 {
            assert(s2[pd(s, q) - 1] == s[pd(s, q) - 1]);
        }
    }
}

pub proof fn lemma_pops(st: TSt, q: nat)
    ensures
        pops(st, q) == (TSt {
            mode: if pd(st.ends, q) < st.ends.len() {
                0
            } else {
                st.mode
            },
            ends: st.ends.take(pd(st.ends, q) as int),
            ..st
        }),
    decreases st.ends.len(),
{
    if st.ends.len() > 0 && st.ends.last() == q {
        let s2 = TSt { mode: 0, ends: st.ends.drop_last(), ..st };
        lemma_pops(s2, q);
        lemma_pd(st.ends.drop_last(), q);
        assert(st.ends.drop_last().take(pd(st.ends.drop_last(), q) as int) =~= st.ends.take(
            pd(st.ends, q) as int,
        ));
    } else {
        assert(st.ends.take(st.ends.len() as int) =~= st.ends);
    }
}

/// Closes every open element ending at `q` (`pops`), scanning the slots from the top.
#[ct::secret(t)]
#[ct::public(q)]
fn tok_pop(t: &mut Tok, q: u64) -> (w: Ghost<nat>)
    requires
        old(t).depth <= 8,
    ensures
        w@ == 8,
        final(t).st() == pops(old(t).st(), q as nat),
        final(t).depth <= old(t).depth,
        final(t).ends == old(t).ends,
        final(t).tag == old(t).tag && final(t).n == old(t).n && final(t).k == old(t).k && final(t).h0 == old(t).h0,
        final(t).mode == old(t).mode || final(t).mode == 0,
{
    let ghost s0 = old(t).st().ends;
    let ghost d0 = old(t).depth as nat;
    let ghost p0 = pd(s0, q as nat);
    proof {
        lemma_pd(s0, q as nat);
        lemma_pops(old(t).st(), q as nat);
    }
    let ghost mut work: nat = 0;
    let mut j: usize = 8;
    while j > 0
        invariant
            j <= 8,
            work == 8 - j,
            d0 == old(t).depth <= 8,
            s0 == old(t).st().ends,
            p0 == pd(s0, q as nat),
            p0 <= d0,
            forall|m: int| p0 <= m < d0 ==> s0[m] == q,
            p0 == 0 || s0[p0 - 1] != q,
            t.depth as nat == (if p0 >= (if d0 <= j { d0 } else { j as nat }) {
                p0
            } else if d0 <= j {
                d0
            } else {
                j as nat
            }),
            t.mode == (if (t.depth as nat) < d0 {
                0
            } else {
                old(t).mode
            }),
            t.ends == old(t).ends,
            t.tag == old(t).tag && t.n == old(t).n && t.k == old(t).k && t.h0 == old(t).h0,
        decreases j,
    {
        proof {
            work = work + 1;
        }
        j -= 1;
        let hit = ((j as u64) + 1 == t.depth) & (t.ends[j] == q);
        let ghost dj = t.depth as nat;
        proof {
            // dj = max(p0, min(d0, j + 1)); a pop at slot j happens exactly when p0 <= j < d0
            if (j as nat) < d0 && p0 <= j {
                assert(dj == j + 1);
                assert(s0[j as int] == q);
                assert(s0[j as int] == t.ends[j as int] as nat);
                assert(hit);
            } else if (j as nat) < d0 {
                assert(dj == p0);
                assert(p0 > j);
                if dj == j + 1 {
                    assert(s0[p0 - 1] != q);
                    assert(s0[j as int] == t.ends[j as int] as nat);
                }
                assert(!hit);
            } else {
                assert(!hit);
            }
        }
        t.depth = t.depth - (hit as u64);
        t.mode = sel64(hit, 0, t.mode);
    }
    proof {
        assert(t.st().ends =~= s0.take(p0 as int));
    }
    Ghost(work)
}


/// The state after the octet `x` at `p` (`adv`): every candidate computed, the mode's selected by masks.
#[ct::secret(t, x)]
#[ct::public(p, len)]
fn tok_adv(t: &mut Tok, x: u64, p: u64, len: u64) -> (w: Ghost<nat>)
    requires
        old(t).inv(len as nat),
        x < 256,
        p < len,
        len <= MAX_DER,
    ensures
        w@ == 16,
        final(t).inv(len as nat),
        final(t).st() == adv(old(t).st(), x as u8, p as nat, len as nat),
{
    proof {
        lemma_bits(x);
    }
    let ghost st0 = t.st();
    let m = t.mode;
    let is_tag = m == 0;
    let is_len = m == 1;
    let is_lx = m == 2;
    let is_con = m == 3;
    let bad = (x & 0x1f) == 0x1f;
    let short = x < 0x80;
    let long = (x >= 0x81) & (x <= 0x83);
    let n2 = t.n * 256 + x;
    let k1 = t.k <= 1;
    let ah = (is_len & short) | (is_lx & k1);
    let nn = sel64(is_len, x, n2);
    let dep = t.depth;
    let dsc = (((t.tag & 0x20) != 0) | ((t.tag == 4) & (dep == 1))) & (dep < 8);
    let e = p + 1 + nn;
    let (top, Ghost(w0)) = tok_top(t, len);
    let ec = sel64(e < top, e, top);
    let push = ah & dsc;
    let con = ah & !dsc & (nn != 0);
    // the mode
    let mah = sel64(con, 3, 0);
    let m_len = sel64(short, mah, sel64(long, 2, 4));
    let m_lx = sel64(k1, mah, 2);
    let m_con = sel64(t.n <= 1, 0, 3);
    let nm = sel64(is_tag, sel64(bad, 4, 1), sel64(is_len, m_len, sel64(is_lx, m_lx, sel64(is_con, m_con, m))));
    // n
    let n_ah = sel64(con, nn, t.n);
    let n_len = sel64(short, n_ah, sel64(long, 0, t.n));
    let n_lx = sel64(k1, n_ah, n2);
    let n_con = sel64(t.n <= 1, t.n, t.n.wrapping_sub(1));
    let nnew = sel64(is_len, n_len, sel64(is_lx, n_lx, sel64(is_con, n_con, t.n)));
    // k
    let k_ah = sel64(con, 0, t.k);
    let k_len = sel64(short, k_ah, sel64(long, x & 0x7f, t.k));
    let k_lx = sel64(k1, k_ah, t.k.wrapping_sub(1));
    let k_con = sel64(t.n <= 1, t.k, t.k + 1);
    let knew = sel64(is_len, k_len, sel64(is_lx, k_lx, sel64(is_con, k_con, t.k)));
    // the tag and the first content octet
    let tagnew = sel64(is_tag & !bad, x, t.tag);
    let h0new = sel64(is_con & (t.k == 0), x, t.h0);
    proof {
        lemma_bits(t.tag);
        assert(desc(st0.tag, st0.ends.len()) == dsc);
    }
    let Ghost(w1) = tok_push(t, push, ec);
    t.mode = nm;
    t.n = nnew;
    t.k = knew;
    t.tag = tagnew;
    t.h0 = h0new;
    proof {
        let sx = x as u8;
        if st0.mode == 1 && sx < 0x80 || st0.mode == 2 && st0.k <= 1 {
            assert(ah);
            assert(nn as nat == (if st0.mode == 1 { sx as nat } else { st0.n * 256 + sx as nat }));
        }
        assert(t.st().ends == adv(st0, sx, p as nat, len as nat).ends);
        assert(t.st() == adv(st0, sx, p as nat, len as nat));
    }
    Ghost(w0 + w1)
}


/// The shape of `b` (`spec_shape`), allocated at `b`'s public length; the pass is `der_shape_into`.
/// Unlabelled: no root's code calls it, so ct-check would check no label here; the secret-reach check follows it as glue.
pub fn der_shape(b: &[u8]) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        b@.len() <= MAX_DER,
    ensures
        r.0@ == spec_shape(b@),
        r.1@ == 25 * b@.len(),
{
    let mut sh: Vec<u8> = vec![0u8; b.len()];
    let w = der_shape_into(b, sh.as_mut_slice());
    (sh, w)
}

/// The shape of `b` (`spec_shape`) into `sh`: a CT root (secret `b`; CTASM-R17, no allocation), one pass of fixed work
/// per octet: 25 units (the octet, `tok_adv`'s 16 and `tok_pop`'s 8).
#[ct::secret(b, sh)]
#[inline(never)]
pub fn der_shape_into(b: &[u8], sh: &mut [u8]) -> (w: Ghost<nat>)
    requires
        b@.len() <= MAX_DER,
        old(sh)@.len() == b@.len(),
    ensures
        final(sh)@ == spec_shape(b@),
        w@ == 25 * b@.len(),
{
    let ghost mut work: nat = 0;
    let len = b.len() as u64;
    let mut t = Tok { mode: 0, tag: 0, n: 0, k: 0, h0: 0, depth: 0, ends: [0u64; 8] };
    let mut i: usize = 0;
    proof {
        lemma_tstate_zero(b@);
        assert(t.st().ends =~= Seq::<nat>::empty());
    }
    while i < b.len()
        invariant
            i <= b@.len(),
            len == b@.len(),
            len <= MAX_DER,
            t.inv(len as nat),
            t.st() == tstate(b@, i as nat),
            sh@.len() == b@.len(),
            sh@.take(i as int) == spec_shape(b@).take(i as int),
            work == 25 * i,
        decreases b@.len() - i,
    {
        let x = b[i] as u64;
        let o = tok_out(&t, x);
        let ghost s0 = sh@;
        sh[i] = o as u8;
        let Ghost(w0) = tok_adv(&mut t, x, i as u64, len);
        let Ghost(w1) = tok_pop(&mut t, i as u64 + 1);
        proof {
            work = work + 1 + w0 + w1;
        }
        proof {
            lemma_tstate_step(b@, i as nat);
            assert(s0.take(i as int) + seq![o as u8] =~= spec_shape(b@).take(i + 1));
            assert(sh@.take(i + 1) =~= s0.take(i as int) + seq![o as u8]);
        }
        i += 1;
    }
    proof {
        assert(sh@ =~= sh@.take(i as int));
        assert(spec_shape(b@) =~= spec_shape(b@).take(i as int));
    }
    Ghost(work)
}


// =====================================================================================================================
// What the parse reads: the pass's state at a well-nested element, and the octets the shape keeps there
// =====================================================================================================================

pub open spec fn nonincr(s: Seq<nat>) -> bool {
    forall|a: int, c: int| 0 <= a < c < s.len() ==> s[a] >= s[c]
}

/// The pass's ends at position `p`: at most `DMAX`, innermost smallest, each past `p` and within the input.
pub open spec fn twf(st: TSt, p: nat, len: nat) -> bool {
    &&& st.ends.len() <= DMAX
    &&& nonincr(st.ends)
    &&& forall|a: int| 0 <= a < st.ends.len() ==> p < #[trigger] st.ends[a] <= len
}

/// The pass at a tag with the open ends `s`.
pub open spec fn at_tag(st: TSt, s: Seq<nat>) -> bool {
    st.mode == 0 && st.ends == s
}

/// What is left of the open ends `s` after the ends at `q` close.
pub open spec fn closed(s: Seq<nat>, q: nat) -> Seq<nat> {
    s.take(pd(s, q) as int)
}

proof fn lemma_pd_tail(s: Seq<nat>, t: Seq<nat>, q: nat)
    requires
        forall|a: int| 0 <= a < t.len() ==> t[a] == q,
    ensures
        pd(s + t, q) == pd(s, q),
    decreases t.len(),
{
    if t.len() > 0 {
        let t2 = t.drop_last();
        assert((s + t).drop_last() =~= s + t2);
        assert((s + t).last() == q);
        lemma_pd_tail(s, t2, q);
    } else {
        assert(s + t =~= s);
    }
}

/// `adv` moves the ends at most by a push of an end in `(p, top]`.
proof fn lemma_adv_ends(st: TSt, x: u8, p: nat, len: nat)
    requires
        twf(st, p, len),
        p < len,
    ensures
        adv(st, x, p, len).ends == st.ends || (st.ends.len() < DMAX && exists|v: nat|
            p < v <= top_end(st.ends, len) && adv(st, x, p, len).ends == st.ends.push(v)),
        adv(st, x, p, len).mode <= 4 || adv(st, x, p, len).mode == st.mode,
{
    let a = adv(st, x, p, len);
    if a.ends != st.ends {
        let top = top_end(st.ends, len);
        let n: nat = if st.mode == 1 {
            x as nat
        } else {
            st.n * 256 + x as nat
        };
        let e = p + 1 + n;
        let v: nat = if e < top {
            e
        } else {
            top
        };
        if st.ends.len() > 0 {
            assert(st.ends[st.ends.len() - 1] > p);
        }
        assert(a.ends == st.ends.push(v));
    }
}

/// The ends after a step keep `twf` at the next position.
proof fn lemma_step_twf(st: TSt, x: u8, p: nat, len: nat)
    requires
        twf(st, p, len),
        p < len,
    ensures
        twf(tstep(st, x, p, len), p + 1, len),
{
    let a = adv(st, x, p, len);
    lemma_adv_ends(st, x, p, len);
    assert(nonincr(a.ends) && forall|i: int| 0 <= i < a.ends.len() ==> p < #[trigger] a.ends[i] <= len) by {
        if a.ends != st.ends {
            let v = choose|v: nat| p < v <= top_end(st.ends, len) && a.ends == st.ends.push(v);
            assert forall|i: int, c: int| 0 <= i < c < a.ends.len() implies a.ends[i] >= a.ends[c] by {
                if c == st.ends.len() {
                    assert(st.ends[i] >= st.ends[st.ends.len() - 1]);
                }
            }
        }
    }
    lemma_pd(a.ends, p + 1);
    lemma_pops(a, p + 1);
    let r = pops(a, p + 1);
    let k = pd(a.ends, p + 1);
    assert forall|i: int| 0 <= i < r.ends.len() implies p + 1 < #[trigger] r.ends[i] <= len by {
        assert(r.ends[i] == a.ends[i]);
        assert(a.ends[i] >= a.ends[k - 1]);
    }
}

/// `twf` at every position.
pub proof fn lemma_twf(b: Seq<u8>, p: nat)
    requires
        p <= b.len(),
    ensures
        twf(tstate(b, p), p, b.len()),
    decreases p,
{
    if p == 0 {
        lemma_tstate_zero(b);
    } else {
        lemma_twf(b, (p - 1) as nat);
        lemma_tstate_step(b, (p - 1) as nat);
        lemma_step_twf(tstate(b, (p - 1) as nat), b[p - 1], (p - 1) as nat, b.len());
    }
}

/// An open element `[.., e_)` whose end is `e_`: whatever it holds, the pass is at a tag at `e_`, with the enclosing ends
/// `s` less those closing at `e_`.
pub proof fn lemma_gar(b: Seq<u8>, p: nat, s: Seq<nat>, e_: nat)
    requires
        p < e_ <= b.len(),
        tstate(b, p).ends.len() > s.len(),
        tstate(b, p).ends.take(s.len() + 1 as int) == s.push(e_),
    ensures
        at_tag(tstate(b, e_), closed(s, e_)),
    decreases e_ - p,
{
    let len = b.len();
    let st = tstate(b, p);
    lemma_twf(b, p);
    lemma_tstate_step(b, p);
    let a = adv(st, b[p as int], p, len);
    lemma_adv_ends(st, b[p as int], p, len);
    let sl = s.len() as int;
    assert(st.ends[sl] == e_) by {
        assert(st.ends.take(sl + 1)[sl] == s.push(e_)[sl]);
    }
    assert(a.ends.len() > sl && a.ends.take(sl + 1) == s.push(e_)) by {
        if a.ends != st.ends {
            let v = choose|v: nat| p < v <= top_end(st.ends, len) && a.ends == st.ends.push(v);
            assert(a.ends.take(sl + 1) =~= st.ends.take(sl + 1));
        }
    }
    lemma_pd(a.ends, p + 1);
    lemma_pops(a, p + 1);
    let st1 = pops(a, p + 1);
    if p + 1 < e_ {
        assert(a.ends[sl] == e_) by {
            assert(a.ends.take(sl + 1)[sl] == s.push(e_)[sl]);
        }
        assert(pd(a.ends, p + 1) > sl);
        assert(st1.ends.take(sl + 1) =~= a.ends.take(sl + 1));
        lemma_gar(b, p + 1, s, e_);
    } else {
        // every end from slot |s| on is e_: the inner ones lie in (p, e_] and below e_ (nonincreasing)
        assert forall|i: int| sl <= i < a.ends.len() implies a.ends[i] == e_ by {
            if i < st.ends.len() {
                assert(st.ends[sl] >= st.ends[i]);
                assert(a.ends[i] == st.ends[i]);
            } else {
                let v = choose|v: nat| p < v <= top_end(st.ends, len) && a.ends == st.ends.push(v);
                assert(st.ends[sl] >= st.ends[st.ends.len() - 1]);
            }
            if i == sl {
                assert(a.ends.take(sl + 1)[sl] == s.push(e_)[sl]);
            }
        }
        let tail = a.ends.subrange(sl, a.ends.len() as int);
        assert(a.ends =~= s + tail) by {
            assert forall|i: int| 0 <= i < sl implies a.ends[i] == s[i] by {
                assert(a.ends.take(sl + 1)[i] == s.push(e_)[i]);
            }
        }
        lemma_pd_tail(s, tail, e_);
        lemma_pd(s, e_);
        assert(closed(s, e_) =~= a.ends.take(pd(a.ends, e_) as int));
    }
}


/// No end closes at `q` when the innermost lies past it.
proof fn lemma_no_pop(st: TSt, q: nat)
    requires
        st.ends.len() == 0 || st.ends.last() != q,
    ensures
        pops(st, q) == st,
{
}

/// The content of a primitive, from offset `j - s` on: the shape keeps `cls`, and the pass is at a tag at its end.
proof fn lemma_con_run(b: Seq<u8>, j: nat, s: nat, e: nat, t: u8, sk: Seq<nat>)
    requires
        s <= j < e <= b.len(),
        e <= top_end(sk, b.len()),
        tstate(b, j).mode == 3,
        tstate(b, j).tag == t,
        tstate(b, j).n == e - j,
        tstate(b, j).k == j - s,
        tstate(b, j).ends == sk,
        j > s ==> tstate(b, j).h0 == b[s as int],
    ensures
        forall|m: int| j <= m < e ==> spec_shape(b)[m] == cls(t, (m - s) as nat, b[s as int], b[m]),
        at_tag(tstate(b, e), closed(sk, e)),
    decreases e - j,
{
    let len = b.len();
    let st = tstate(b, j);
    lemma_twf(b, j);
    lemma_tstate_step(b, j);
    let a = adv(st, b[j as int], j, len);
    if sk.len() > 0 {
        assert(sk[sk.len() - 1] >= e);
    }
    if j + 1 == e {
        lemma_pops(a, e);
    } else {
        lemma_no_pop(a, j + 1);
        lemma_con_run(b, j + 1, s, e, t, sk);
    }
}

/// The header of an element at a tag `i` inside its container: the pass's states at its length octets.
proof fn lemma_hdr_walk(b: Seq<u8>, i: nat, sk: Seq<nat>)
    requires
        at_tag(tstate(b, i), sk),
        i < top_end(sk, b.len()),
        i < b.len(),
        b[i as int] & 0x1f != 0x1f,
    ensures
        i + 1 < top_end(sk, b.len()) ==> tstate(b, i + 1) == (TSt { mode: 1, tag: b[i as int], ..tstate(b, i) }),
        i + 2 < top_end(sk, b.len()) && 0x81 <= b[i as int + 1] <= 0x83 ==> tstate(b, i + 2) == (TSt {
            mode: 2,
            tag: b[i as int],
            k: (b[i as int + 1] - 0x80) as nat,
            n: 0,
            ..tstate(b, i)
        }),
        i + 3 < top_end(sk, b.len()) && 0x82 <= b[i as int + 1] <= 0x83 ==> tstate(b, i + 3) == (TSt {
            mode: 2,
            tag: b[i as int],
            k: (b[i as int + 1] - 0x81) as nat,
            n: b[i as int + 2] as nat,
            ..tstate(b, i)
        }),
        i + 4 < top_end(sk, b.len()) && b[i as int + 1] == 0x83 ==> tstate(b, i + 4) == (TSt {
            mode: 2,
            tag: b[i as int],
            k: 1,
            n: b[i as int + 2] as nat * 256 + b[i as int + 3] as nat,
            ..tstate(b, i)
        }),
{
    let len = b.len();
    let top = top_end(sk, len);
    lemma_twf(b, i);
    if sk.len() > 0 {
        assert(sk[0] >= sk[sk.len() - 1]);
    }
    if i + 1 < top {
        lemma_tstate_step(b, i);
        lemma_no_pop(adv(tstate(b, i), b[i as int], i, len), i + 1);
        if i + 2 < top {
            lemma_tstate_step(b, i + 1);
            if 0x81 <= b[i as int + 1] <= 0x83 {
                lemma_no_pop(adv(tstate(b, i + 1), b[i as int + 1], i + 1, len), i + 2);
                if i + 3 < top && 0x82 <= b[i as int + 1] {
                    lemma_tstate_step(b, i + 2);
                    lemma_no_pop(adv(tstate(b, i + 2), b[i as int + 2], i + 2, len), i + 3);
                    if i + 4 < top && b[i as int + 1] == 0x83 {
                        lemma_tstate_step(b, i + 3);
                        lemma_no_pop(adv(tstate(b, i + 3), b[i as int + 3], i + 3, len), i + 4);
                    }
                }
            }
        }
    }
}

/// After the header of an element whose content `[s, e)` lies in its container.
proof fn lemma_after(b: Seq<u8>, p: nat, nn: nat, e: nat, sk: Seq<nat>)
    requires
        p < b.len(),
        tstate(b, p).ends == sk,
        tstate(b, p + 1) == pops(after_hdr(tstate(b, p), nn, p + 1, b.len()), p + 1),
        p + 1 + nn == e,
        e <= top_end(sk, b.len()),
    ensures
        desc(tstate(b, p).tag, sk.len()) && p + 1 < e ==> at_tag(tstate(b, p + 1), sk.push(e)),
        !desc(tstate(b, p).tag, sk.len()) ==> forall|m: int|
            p + 1 <= m < e ==> spec_shape(b)[m] == cls(tstate(b, p).tag, (m - p - 1) as nat, b[p as int + 1], b[m]),
        at_tag(tstate(b, e), closed(sk, e)),
{
    let len = b.len();
    let s = p + 1;
    let st = tstate(b, p);
    let top = top_end(sk, len);
    let a = after_hdr(st, nn, s, len);
    lemma_twf(b, p);
    if sk.len() > 0 {
        assert(sk[0] >= sk[sk.len() - 1]);
    }
    if desc(st.tag, sk.len()) {
        assert(a.ends == sk.push(e));
        if s < e {
            lemma_no_pop(a, s);
            assert(tstate(b, s).ends.take(sk.len() + 1 as int) =~= sk.push(e));
            lemma_gar(b, s, sk, e);
        } else {
            lemma_pops(a, s);
            lemma_pd_tail(sk, seq![e], e);
            assert(sk + seq![e] =~= sk.push(e));
            lemma_pd(sk, e);
            assert(pd(sk.push(e), e) == pd(sk, e));
            assert(closed(sk, e) =~= sk.push(e).take(pd(sk.push(e), e) as int));
        }
    } else if nn == 0 {
        lemma_pops(a, s);
    } else {
        lemma_no_pop(a, s);
        lemma_con_run(b, s, s, e, st.tag, sk);
    }
}

/// An element at a tag `i` that lies in its container (`spec_tlv` gives `[s, e)`, `e` at most the container's end): the
/// shape keeps its header octets; the pass enters it (at a tag with its end pushed) or keeps `cls` of its content; and
/// it is at a tag at `e`, with the ends closing there closed.
pub proof fn lemma_elem(b: Seq<u8>, i: nat, sk: Seq<nat>)
    requires
        at_tag(tstate(b, i), sk),
        i < top_end(sk, b.len()),
        spec_tlv(b, i as int) is Some,
        spec_tlv(b, i as int)->Some_0.2 <= top_end(sk, b.len()),
    ensures
        ({
            let (t, s, e) = spec_tlv(b, i as int)->Some_0;
            &&& forall|m: int| i <= m < s ==> spec_shape(b)[m] == b[m]
            &&& desc(t, sk.len()) && s < e ==> at_tag(tstate(b, s as nat), sk.push(e as nat))
            &&& !desc(t, sk.len()) ==> forall|m: int|
                s <= m < e ==> spec_shape(b)[m] == cls(t, (m - s) as nat, b[s], b[m])
            &&& at_tag(tstate(b, e as nat), closed(sk, e as nat))
        }),
{
    let len = b.len();
    let (t, s, e) = spec_tlv(b, i as int)->Some_0;
    lemma_hdr_walk(b, i, sk);
    let l = b[i as int + 1];
    let p = (s - 1) as nat;
    lemma_tstate_step(b, p);
    if l < 0x80 {
        lemma_after(b, p, l as nat, e as nat, sk);
    } else if l == 0x81 {
        lemma_after(b, p, b[i as int + 2] as nat, e as nat, sk);
    } else if l == 0x82 {
        lemma_after(b, p, b[i as int + 2] as nat * 256 + b[i as int + 3] as nat, e as nat, sk);
    } else {
        assert(l == 0x83);
        assert((b[i as int + 2] as nat * 256 + b[i as int + 3] as nat) * 256 + b[i as int + 4] as nat == b[i as int + 2] as int * 65536
            + b[i as int + 3] as int * 256 + b[i as int + 4] as int);
        lemma_after(b, p, (b[i as int + 2] as nat * 256 + b[i as int + 3] as nat) * 256 + b[i as int + 4] as nat, e as nat, sk);
    }
}


/// The innermost open end lies within the input.
pub proof fn lemma_top_le(b: Seq<u8>, i: nat, sk: Seq<nat>)
    requires
        tstate(b, i).ends == sk,
    ensures
        top_end(sk, b.len()) <= b.len(),
{
    if i <= b.len() {
        lemma_twf(b, i);
        if sk.len() > 0 {
            assert(sk[sk.len() - 1] <= b.len());
        }
    } else {
        reveal_with_fuel(tstate, 1);
    }
}

/// The element at a tag `i` in its container reads the same in the shape as in `b` whenever either reading lies in the
/// container (`fits`).
pub open spec fn fits(x: Seq<u8>, i: nat, top: nat) -> bool {
    spec_tlv(x, i as int) is Some && spec_tlv(x, i as int)->Some_0.2 <= top
}

pub proof fn lemma_tlv_agree(b: Seq<u8>, i: nat, sk: Seq<nat>)
    requires
        at_tag(tstate(b, i), sk),
        i < top_end(sk, b.len()),
    ensures
        fits(b, i, top_end(sk, b.len())) == fits(spec_shape(b), i, top_end(sk, b.len())),
        fits(b, i, top_end(sk, b.len())) ==> spec_tlv(spec_shape(b), i as int) == spec_tlv(b, i as int),
{
    let len = b.len();
    let top = top_end(sk, len);
    let sh = spec_shape(b);
    lemma_top_le(b, i, sk);
    lemma_twf(b, i);
    if sk.len() > 0 {
        assert(sk[0] >= sk[sk.len() - 1]);
    }
    assert(i < len);
    let ii = i as int;
    assert(sh[ii] == b[ii]);
    if fits(b, i, top) {
        lemma_elem(b, i, sk);
        let (t, s, e) = spec_tlv(b, ii)->Some_0;
        assert(sh[ii + 1] == b[ii + 1]);
        if s >= ii + 3 {
            assert(sh[ii + 2] == b[ii + 2]);
        }
        if s >= ii + 4 {
            assert(sh[ii + 3] == b[ii + 3]);
        }
        if s >= ii + 5 {
            assert(sh[ii + 4] == b[ii + 4]);
        }
    }
    if fits(sh, i, top) {
        let (t, s, e) = spec_tlv(sh, ii)->Some_0;
        assert(b[ii] & 0x1f != 0x1f);
        lemma_hdr_walk(b, i, sk);
        assert(sh[ii + 1] == b[ii + 1]);
        if s >= ii + 3 {
            assert(sh[ii + 2] == b[ii + 2]);
        }
        if s >= ii + 4 {
            assert(sh[ii + 3] == b[ii + 3]);
        }
        if s >= ii + 5 {
            assert(sh[ii + 4] == b[ii + 4]);
        }
        assert(spec_tlv(b, ii) == spec_tlv(sh, ii));
    }
}

/// `closed` keeps every end when none is at `q`.
pub proof fn lemma_closed_keep(sk: Seq<nat>, q: nat)
    requires
        sk.len() == 0 || sk.last() != q,
    ensures
        closed(sk, q) == sk,
{
    assert(sk.take(sk.len() as int) =~= sk);
}

/// The element of tag `tag` at a tag `i` inside its container ending at `top`, read from the shape `sh` (only): its
/// content `[s, e)` when it lies in the container; `None` when `b`'s has another tag, is malformed or overruns `top`.
pub fn lay_expect(sh: &[u8], i: usize, tag: u8, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r:
    Option<(usize, usize)>)
    requires
        sh@ == spec_shape(b),
        at_tag(tstate(b, i as nat), sk),
        top as nat == top_end(sk, b.len()),
        i < top,
    ensures
        match r {
            None => match spec_expect(b, i as int, tag) {
                None => true,
                Some((s, e)) => e > top,
            },
            Some((s, e)) => {
                &&& spec_expect(b, i as int, tag) == Some((s as int, e as int))
                &&& i < s <= e <= top
                &&& forall|m: int| i <= m < s ==> sh@[m] == b[m]
                &&& desc(tag, sk.len()) && s < e ==> at_tag(tstate(b, s as nat), sk.push(e as nat))
                &&& !desc(tag, sk.len()) ==> forall|m: int|
                    s <= m < e ==> sh@[m] == cls(tag, (m - s) as nat, b[s as int], b[m])
                &&& at_tag(tstate(b, e as nat), closed(sk, e as nat))
            },
        },
{
    proof {
        lemma_tlv_agree(b, i as nat, sk);
    }
    match expect(sh, i, tag) {
        None => None,
        Some((s, e)) => {
            if e > top {
                None
            } else {
                proof {
                    lemma_elem(b, i as nat, sk);
                }
                Some((s, e))
            }
        },
    }
}

/// Any element at a tag `i` inside its container (`lay_expect` without the tag).
pub fn lay_tlv(sh: &[u8], i: usize, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: Option<
    (u8, usize, usize),
>)
    requires
        sh@ == spec_shape(b),
        at_tag(tstate(b, i as nat), sk),
        top as nat == top_end(sk, b.len()),
        i < top,
    ensures
        match r {
            None => match spec_tlv(b, i as int) {
                None => true,
                Some((t, s, e)) => e > top,
            },
            Some((t, s, e)) => {
                &&& spec_tlv(b, i as int) == Some((t, s as int, e as int))
                &&& i < s <= e <= top
                &&& at_tag(tstate(b, e as nat), closed(sk, e as nat))
            },
        },
{
    proof {
        lemma_tlv_agree(b, i as nat, sk);
    }
    match tlv(sh, i) {
        None => None,
        Some((t, s, e)) => {
            if e > top {
                None
            } else {
                proof {
                    lemma_elem(b, i as nat, sk);
                }
                Some((t, s, e))
            }
        },
    }
}

/// An INTEGER at a tag `i` inside its container: its magnitude's start and its end (`spec_expect` then `spec_uint`).
pub fn lay_int(sh: &[u8], i: usize, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: Option<
    (usize, usize),
>)
    requires
        sh@ == spec_shape(b),
        at_tag(tstate(b, i as nat), sk),
        top as nat == top_end(sk, b.len()),
        i < top,
    ensures
        match r {
            None => match spec_expect(b, i as int, 2) {
                None => true,
                Some((s, e)) => e > top || spec_uint(b, s, e) is None,
            },
            Some((m, e)) => {
                &&& spec_expect(b, i as int, 2) matches Some((s, e2)) && e2 == e && spec_uint(b, s, e as int) == Some(
                    m as int,
                )
                &&& i < m <= e <= top
                &&& at_tag(tstate(b, e as nat), closed(sk, e as nat))
            },
        },
{
    match lay_expect(sh, i, 2, top, Ghost(b), Ghost(sk)) {
        None => None,
        Some((s, e)) => {
            proof {
                assert(2u8 & 0x20u8 == 0u8) by (bit_vector);
                assert(!desc(2, sk.len()));
                if s < e {
                    assert(sh@[s as int] == iclass(b[s as int]));
                    if e - s >= 2 && b[s as int] == 0 {
                        let y = b[s + 1];
                        assert(sh@[s + 1] == y & 0x80);
                        assert((y & 0x80 < 0x80) == (y < 0x80)) by (bit_vector);
                    }
                }
            }
            match uint(sh, s, e) {
                None => None,
                Some(m) => Some((m, e)),
            }
        },
    }
}


/// `lay_expect` at a position `i` up to the container's end `top` (at `top`, none fits): on `Some`, the next sibling's
/// position `e` is again at a tag in the container when `e < top`.
pub fn lay_expect_at(sh: &[u8], i: usize, tag: u8, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r:
    Option<(usize, usize)>)
    requires
        sh@ == spec_shape(b),
        i <= top,
        top as nat == top_end(sk, b.len()),
        top as nat <= b.len(),
        i < top ==> at_tag(tstate(b, i as nat), sk),
    ensures
        match r {
            None => match spec_expect(b, i as int, tag) {
                None => true,
                Some((s, e)) => e > top,
            },
            Some((s, e)) => {
                &&& spec_expect(b, i as int, tag) == Some((s as int, e as int))
                &&& i < s <= e <= top
                &&& desc(tag, sk.len()) && s < e ==> at_tag(tstate(b, s as nat), sk.push(e as nat))
                &&& e < top ==> at_tag(tstate(b, e as nat), sk)
            },
        },
{
    if i >= top {
        return None;
    }
    let r = lay_expect(sh, i, tag, top, Ghost(b), Ghost(sk));
    proof {
        if let Some((s, e)) = r {
            if e < top {
                lemma_closed_keep(sk, e as nat);
            }
        }
    }
    r
}

/// `lay_int` at a position `i` up to the container's end `top`, as `lay_expect_at`.
pub fn lay_int_at(sh: &[u8], i: usize, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: Option<
    (usize, usize),
>)
    requires
        sh@ == spec_shape(b),
        i <= top,
        top as nat == top_end(sk, b.len()),
        top as nat <= b.len(),
        i < top ==> at_tag(tstate(b, i as nat), sk),
    ensures
        match r {
            None => match spec_expect(b, i as int, 2) {
                None => true,
                Some((s, e)) => e > top || spec_uint(b, s, e) is None,
            },
            Some((m, e)) => {
                &&& spec_expect(b, i as int, 2) matches Some((s, e2)) && e2 == e && spec_uint(b, s, e as int) == Some(
                    m as int,
                )
                &&& i < m <= e <= top
                &&& e < top ==> at_tag(tstate(b, e as nat), sk)
            },
        },
{
    if i >= top {
        return None;
    }
    let r = lay_int(sh, i, top, Ghost(b), Ghost(sk));
    proof {
        if let Some((m, e)) = r {
            if e < top {
                lemma_closed_keep(sk, e as nat);
            }
        }
    }
    r
}

} // verus!
