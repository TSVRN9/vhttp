//! The PEM shape of a secret PEM file: one left-to-right pass, a CT root whose work depends only on the input's length
//! (`pem_shape`), that keeps what `pem`'s line scan branches on and maps the rest to its class. The scan (`pem::pem_step`)
//! reads the shape, which is declared public, and the block text reaches the decode only through `pem::pem_text` and
//! `b64`'s roots.
//!
//! `spec_pem_shape(b)` is `b` with each octet kept or replaced by its class (`cls`):
//! - every octet of a dash line, a line (LF-terminated, RFC 7468 §2) whose first octet other than SP, HTAB or CR is `-`:
//!   kept (the `-----BEGIN <label>-----` and `-----END <label>-----` boundaries and their labels, public framing);
//! - on any other line: LF, SP, HTAB, CR and `=` kept; an RFC 4648 alphabet character as `A`; anything else as 0.
//! So the shape shows the line breaks, the trimmed extent of each line, the boundaries, the `=` pads (the decoded length
//! mod 3) and where a text line holds a character outside the alphabet (a reject); a well-formed block's text characters
//! all show as `A`.
use crate::load::b64::*;
use crate::load::dershape::sel64;
use crate::load::pem::*;
use vstd::prelude::*;

verus! {

/// The class of `c` on a line that is not a dash line.
pub open spec fn cls(c: u8) -> u8 {
    if c == 10 || is_ws(c) || c == 61 {
        c
    } else if spec_val(c) is Some {
        65
    } else {
        0
    }
}

/// The pass's state after `c`: 0 in a line's leading whitespace, 1 on a dash line, 2 on any other line.
pub open spec fn pstep(st: nat, c: u8) -> nat {
    if c == 10 {
        0
    } else if st == 0 {
        if is_ws(c) {
            0
        } else if c == 45 {
            1
        } else {
            2
        }
    } else {
        st
    }
}

/// The shape's octet for `c` in state `st`.
pub open spec fn pout(st: nat, c: u8) -> u8 {
    if st == 1 || (st == 0 && c == 45) {
        c
    } else {
        cls(c)
    }
}

/// The state before `b[p]`.
#[verifier::opaque]
pub open spec fn pstate(b: Seq<u8>, p: nat) -> nat
    decreases p,
{
    if p == 0 || p > b.len() {
        0
    } else {
        pstep(pstate(b, (p - 1) as nat), b[p - 1])
    }
}

pub open spec fn spec_pem_shape(b: Seq<u8>) -> Seq<u8> {
    Seq::new(b.len(), |k: int| pout(pstate(b, k as nat), b[k]))
}

pub proof fn lemma_pstate_step(b: Seq<u8>, p: nat)
    requires
        p < b.len(),
    ensures
        pstate(b, p + 1) == pstep(pstate(b, p), b[p as int]),
        pstate(b, p) <= 2,
    decreases p,
{
    reveal(pstate);
    if p > 0 {
        lemma_pstate_step(b, (p - 1) as nat);
    }
}

pub proof fn lemma_pstate_zero(b: Seq<u8>)
    ensures
        pstate(b, 0) == 0,
{
    reveal(pstate);
}

/// The class keeps what the scan compares: LF, the whitespace, the base64 text characters; and is never `-`.
pub proof fn lemma_cls(c: u8)
    ensures
        (cls(c) == 10) == (c == 10),
        is_ws(cls(c)) == is_ws(c),
        (spec_val(cls(c)) is Some || cls(c) == 61) == (spec_val(c) is Some || c == 61),
        cls(c) != 45,
{
}

/// The shape and `b` agree pointwise on LF, whitespace and base64 text characters.
pub proof fn lemma_shape_pt(b: Seq<u8>)
    ensures
        spec_pem_shape(b).len() == b.len(),
        forall|k: int|
            0 <= k < b.len() ==> {
                let s = #[trigger] spec_pem_shape(b)[k];
                &&& (s == 10) == (b[k] == 10)
                &&& is_ws(s) == is_ws(b[k])
                &&& (spec_val(s) is Some || s == 61) == (spec_val(b[k]) is Some || b[k] == 61)
            },
{
    assert forall|k: int| 0 <= k < b.len() implies {
        let s = #[trigger] spec_pem_shape(b)[k];
        &&& (s == 10) == (b[k] == 10)
        &&& is_ws(s) == is_ws(b[k])
        &&& (spec_val(s) is Some || s == 61) == (spec_val(b[k]) is Some || b[k] == 61)
    } by {
        lemma_cls(b[k]);
    }
}

/// From a line start `i` in state 0 through leading whitespace `[i, a)`, the state stays 0.
proof fn lemma_lead(b: Seq<u8>, i: int, a: int)
    requires
        0 <= i <= a < b.len(),
        pstate(b, i as nat) == 0,
        forall|k: int| i <= k < a ==> is_ws(#[trigger] b[k]),
    ensures
        pstate(b, a as nat) == 0,
    decreases a - i,
{
    if i < a {
        lemma_pstate_step(b, i as nat);
        lemma_lead(b, i + 1, a);
    }
}

/// On a dash line from `a` (state 0, `b[a] == '-'`) to the next LF at or past `j`, the state is 1 past `a`.
proof fn lemma_dash(b: Seq<u8>, a: int, k: int)
    requires
        0 <= a < k <= b.len(),
        pstate(b, a as nat) == 0,
        b[a] == 45,
        forall|m: int| a <= m < k ==> #[trigger] b[m] != 10,
    ensures
        pstate(b, k as nat) == 1,
    decreases k - a,
{
    lemma_pstate_step(b, (k - 1) as nat);
    if k - 1 > a {
        lemma_dash(b, a, k - 1);
    }
}

/// A trimmed line `[a, z)` of a line starting at `i` in state 0 (no LF in `[i, z)`, whitespace in `[i, a)`, `b[a]` not
/// whitespace): if it starts with `-`, the shape keeps it whole; otherwise the shape's line does not start with `-`.
pub proof fn lemma_line(b: Seq<u8>, i: int, a: int, z: int)
    requires
        0 <= i <= a < z <= b.len(),
        pstate(b, i as nat) == 0,
        forall|k: int| i <= k < a ==> is_ws(#[trigger] b[k]),
        forall|k: int| i <= k < z ==> #[trigger] b[k] != 10,
        !is_ws(b[a]),
    ensures
        b[a] == 45 ==> spec_pem_shape(b).subrange(a, z) == b.subrange(a, z),
        b[a] != 45 ==> spec_pem_shape(b)[a] != 45,
{
    lemma_lead(b, i, a);
    lemma_cls(b[a]);
    if b[a] == 45 {
        assert forall|k: int| a <= k < z implies #[trigger] spec_pem_shape(b)[k] == b[k] by {
            if k > a {
                lemma_dash(b, a, k);
            }
        }
        assert(spec_pem_shape(b).subrange(a, z) =~= b.subrange(a, z));
    }
}

/// One octet of the pass (`pout`, `pstep`), masked.
#[ct::secret(st, c)]
fn pem_oct(st: u64, c: u64) -> (r: (u64, u64))
    requires
        st <= 2,
        c < 256,
    ensures
        r.0 == pout(st as nat, c as u8) as u64,
        r.1 == pstep(st as nat, c as u8) as u64,
        r.1 <= 2,
{
    let lf = c == 10;
    let ws = (c == 32) | (c == 9) | (c == 13);
    let (_, al) = val_ct(c);
    let cl = sel64(lf | ws | (c == 61), c, sel64(al, 65, 0));
    let keep = (st == 1) | ((st == 0) & (c == 45));
    let o = sel64(keep, c, cl);
    let n = sel64(lf, 0, sel64(st == 0, sel64(ws, 0, sel64(c == 45, 1, 2)), st));
    (o, n)
}

/// The shape of `b` (`spec_pem_shape`), allocated at `b`'s public length; the pass is `pem_shape_into`.
/// Unlabelled: no root's code calls it, so ct-check would check no label here; the secret-reach check follows it as glue.
pub fn pem_shape(b: &[u8]) -> (r: (Vec<u8>, Ghost<nat>))
    ensures
        r.0@ == spec_pem_shape(b@),
        r.1@ == b@.len(),
{
    let mut sh: Vec<u8> = vec![0u8; b.len()];
    let w = pem_shape_into(b, sh.as_mut_slice());
    (sh, w)
}

/// The shape of `b` (`spec_pem_shape`) into `sh`: a CT root (`b` secret; CTASM-R17, no allocation), one pass of fixed
/// work per octet.
#[ct::secret(b, sh)]
#[inline(never)]
pub fn pem_shape_into(b: &[u8], sh: &mut [u8]) -> (w: Ghost<nat>)
    requires
        old(sh)@.len() == b@.len(),
    ensures
        final(sh)@ == spec_pem_shape(b@),
        w@ == b@.len(),
{
    let ghost mut work: nat = 0;
    let mut st: u64 = 0;
    let mut i: usize = 0;
    proof {
        lemma_pstate_zero(b@);
    }
    while i < b.len()
        invariant
            i <= b@.len(),
            st as nat == pstate(b@, i as nat),
            st <= 2,
            sh@.len() == b@.len(),
            sh@.take(i as int) == spec_pem_shape(b@).take(i as int),
            work == i,
        decreases b@.len() - i,
    {
        let (o, n) = pem_oct(st, b[i] as u64);
        let ghost s0 = sh@;
        sh[i] = o as u8;
        proof {
            lemma_pstate_step(b@, i as nat);
            assert(s0.take(i as int) + seq![o as u8] =~= spec_pem_shape(b@).take(i + 1));
            assert(sh@.take(i + 1) =~= s0.take(i as int) + seq![o as u8]);
            work = work + 1;
        }
        st = n;
        i += 1;
    }
    proof {
        assert(sh@ =~= sh@.take(i as int));
        assert(spec_pem_shape(b@) =~= spec_pem_shape(b@).take(i as int));
    }
    Ghost(work)
}

} // verus!
