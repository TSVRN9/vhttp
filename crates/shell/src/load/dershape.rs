//! The DER shape of a secret DER string (sc-load-parse-ct): one left-to-right pass, a CT root whose work depends only on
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
fn tok_top(t: &Tok, len: u64) -> (r: u64)
    requires
        t.depth <= 8,
    ensures
        r as nat == top_end(t.st().ends, len as nat),
{
    let mut acc: u64 = 0;
    let mut j: usize = 0;
    while j < 8
        invariant
            j <= 8,
            t.depth <= 8,
            acc == (if 1 <= t.depth <= j {
                t.ends[t.depth - 1]
            } else {
                0
            }),
        decreases 8 - j,
    {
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
    sel64(t.depth == 0, len, acc)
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
fn tok_push(t: &mut Tok, push: bool, v: u64)
    requires
        old(t).depth <= 8,
        push ==> old(t).depth < 8,
    ensures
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
    let d = t.depth;
    let ghost e0 = t.ends;
    let mut j: usize = 0;
    while j < 8
        invariant
            j <= 8,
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
fn tok_pop(t: &mut Tok, q: u64)
    requires
        old(t).depth <= 8,
    ensures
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
    let mut j: usize = 8;
    while j > 0
        invariant
            j <= 8,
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
}


/// The state after the octet `x` at `p` (`adv`): every candidate computed, the mode's selected by masks.
#[ct::secret(t, x)]
#[ct::public(p, len)]
fn tok_adv(t: &mut Tok, x: u64, p: u64, len: u64)
    requires
        old(t).inv(len as nat),
        x < 256,
        p < len,
        len <= MAX_DER,
    ensures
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
    let top = tok_top(t, len);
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
    tok_push(t, push, ec);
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
}


/// The shape of `b` (`spec_shape`): a CT root (secret `b`), one pass of fixed work per octet.
#[ct::secret(b)]
pub fn der_shape(b: &[u8]) -> (sh: Vec<u8>)
    requires
        b@.len() <= MAX_DER,
    ensures
        sh@ == spec_shape(b@),
{
    let len = b.len() as u64;
    let mut t = Tok { mode: 0, tag: 0, n: 0, k: 0, h0: 0, depth: 0, ends: [0u64; 8] };
    let mut sh: Vec<u8> = Vec::with_capacity(b.len());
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
            sh@ == spec_shape(b@).take(i as int),
        decreases b@.len() - i,
    {
        let x = b[i] as u64;
        let o = tok_out(&t, x);
        sh.push(o as u8);
        tok_adv(&mut t, x, i as u64, len);
        tok_pop(&mut t, i as u64 + 1);
        proof {
            lemma_tstate_step(b@, i as nat);
            assert(sh@ =~= spec_shape(b@).take(i + 1));
        }
        i += 1;
    }
    proof {
        assert(sh@ =~= spec_shape(b@));
    }
    sh
}

} // verus!
