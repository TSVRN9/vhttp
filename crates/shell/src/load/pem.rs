//! RFC 7468 textual encoding. Line based: a line ends at LF or at the end of input, and is trimmed of SP, HTAB and CR
//! at both ends (§3: lines may be padded; CR belongs to the CRLF line ending). Outside a block every line that is not a
//! `-----BEGIN <label>-----` boundary is ignored (§2: text before and after the encapsulation boundaries is permitted).
//! Inside a block (§3) the lines are base64 text (§4 of RFC 4648 via `load::b64`) up to the matching
//! `-----END <label>-----`. Each octet is read a bounded number of times (O(d)).
use crate::load::b64::*;
use crate::load::der::bytes_eq;
use vstd::prelude::*;

verus! {

pub struct SpecPemBlock {
    pub label: Seq<u8>,
    pub der: Seq<u8>,
}

pub struct PemBlock {
    pub label: Vec<u8>,
    pub der: Vec<u8>,
}

impl View for PemBlock {
    type V = SpecPemBlock;

    open spec fn view(&self) -> SpecPemBlock {
        SpecPemBlock { label: self.label@, der: self.der@ }
    }
}

impl DeepView for PemBlock {
    type V = SpecPemBlock;

    open spec fn deep_view(&self) -> SpecPemBlock {
        self@
    }
}

/// `-----BEGIN ` (RFC 7468 §2).
pub open spec fn begin_pre() -> Seq<u8> {
    seq![45u8, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32]
}

/// `-----END `.
pub open spec fn end_pre() -> Seq<u8> {
    seq![45u8, 45, 45, 45, 45, 69, 78, 68, 32]
}

/// `-----`.
pub open spec fn dashes() -> Seq<u8> {
    seq![45u8, 45, 45, 45, 45]
}

pub open spec fn is_ws(c: u8) -> bool {
    c == 32 || c == 9 || c == 13
}

/// The end of the line starting at `i`: the index of the next LF, or the end of input.
pub open spec fn spec_eol(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if i >= b.len() {
        b.len() as int
    } else if i < 0 || b[i] == 10 {
        i
    } else {
        spec_eol(b, i + 1)
    }
}

/// `b[a..j)` without its leading whitespace: the start.
pub open spec fn spec_trim_l(b: Seq<u8>, a: int, j: int) -> int
    decreases j - a,
{
    if a < j && 0 <= a && is_ws(b[a]) {
        spec_trim_l(b, a + 1, j)
    } else {
        a
    }
}

/// `b[a..z)` without its trailing whitespace: the end.
pub open spec fn spec_trim_r(b: Seq<u8>, a: int, z: int) -> int
    decreases z - a,
{
    if a < z && 0 <= a && z <= b.len() && is_ws(b[z - 1]) {
        spec_trim_r(b, a, z - 1)
    } else {
        z
    }
}

pub open spec fn label_ok(l: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < l.len() ==> 0x20 <= #[trigger] l[k] <= 0x7e
}

/// The label of a boundary line `-----BEGIN <label>-----`.
pub open spec fn spec_begin(line: Seq<u8>) -> Option<Seq<u8>> {
    if line.len() >= 16 && line.subrange(0, 11) == begin_pre() && line.subrange(line.len() - 5, line.len() as int)
        == dashes() && label_ok(line.subrange(11, line.len() - 5)) {
        Some(line.subrange(11, line.len() - 5))
    } else {
        None
    }
}

/// The line `-----END <label>-----`.
pub open spec fn end_line(l: Seq<u8>) -> Seq<u8> {
    end_pre() + l + dashes()
}

/// A base64 text line: the alphabet and `=` only.
pub open spec fn b64_line(line: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < line.len() ==> spec_val(#[trigger] line[k]) is Some || line[k] == 61
}

/// The lines of `b` from `i` on. `open` is the label and the text so far of the block being read.
pub open spec fn spec_pem_from(
    b: Seq<u8>,
    i: int,
    blocks: Seq<SpecPemBlock>,
    open: Option<(Seq<u8>, Seq<u8>)>,
) -> Option<Seq<SpecPemBlock>>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        if open is None {
            Some(blocks)
        } else {
            None
        }
    } else {
        let j = spec_eol(b, i);
        let a = spec_trim_l(b, i, j);
        let z = spec_trim_r(b, a, j);
        let line = b.subrange(a, z);
        let nx: int = if j < b.len() {
            j + 1
        } else {
            b.len() as int
        };
        if nx <= i {
            None
        } else {
            match open {
                None => match spec_begin(line) {
                    Some(l) => spec_pem_from(b, nx, blocks, Some((l, Seq::empty()))),
                    None => spec_pem_from(b, nx, blocks, None),
                },
                Some((l, t)) => if line == end_line(l) {
                    match spec_b64(t) {
                        Some(d) => spec_pem_from(b, nx, blocks.push(SpecPemBlock { label: l, der: d }), None),
                        None => None,
                    }
                } else if line.len() == 0 {
                    spec_pem_from(b, nx, blocks, open)
                } else if b64_line(line) {
                    spec_pem_from(b, nx, blocks, Some((l, t + line)))
                } else {
                    None
                },
            }
        }
    }
}

/// The PEM blocks of `b`, in order (possibly none); `None` for a malformed block.
pub open spec fn spec_pem(b: Seq<u8>) -> Option<Seq<SpecPemBlock>> {
    spec_pem_from(b, 0, Seq::empty(), None)
}

proof fn lemma_eol(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= spec_eol(b, i) <= b.len(),
    decreases b.len() - i,
{
    if i < b.len() && b[i] != 10 {
        lemma_eol(b, i + 1);
    }
}

proof fn lemma_trim(b: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= b.len(),
    ensures
        i <= spec_trim_l(b, i, j) <= j,
        spec_trim_l(b, i, j) <= spec_trim_r(b, spec_trim_l(b, i, j), j) <= j,
{
    lemma_trim_l(b, i, j);
    lemma_trim_r(b, spec_trim_l(b, i, j), j);
}

proof fn lemma_trim_l(b: Seq<u8>, a: int, j: int)
    requires
        0 <= a <= j <= b.len(),
    ensures
        a <= spec_trim_l(b, a, j) <= j,
    decreases j - a,
{
    if a < j && is_ws(b[a]) {
        lemma_trim_l(b, a + 1, j);
    }
}

proof fn lemma_trim_r(b: Seq<u8>, a: int, z: int)
    requires
        0 <= a <= z <= b.len(),
    ensures
        a <= spec_trim_r(b, a, z) <= z,
    decreases z - a,
{
    if a < z && is_ws(b[z - 1]) {
        lemma_trim_r(b, a, z - 1);
    }
}

fn is_ws_exec(c: u8) -> (r: bool)
    ensures
        r == is_ws(c),
{
    c == 32 || c == 9 || c == 13
}

/// `spec_eol`.
fn eol(b: &[u8], i: usize) -> (r: usize)
    requires
        i <= b@.len(),
    ensures
        r as int == spec_eol(b@, i as int),
{
    let mut k = i;
    while k < b.len() && b[k] != 10
        invariant
            i <= k <= b@.len(),
            spec_eol(b@, i as int) == spec_eol(b@, k as int),
        decreases b@.len() - k,
    {
        k += 1;
    }
    k
}

/// `spec_trim_l` then `spec_trim_r`: the trimmed range of `b[i..j)`.
fn trim(b: &[u8], i: usize, j: usize) -> (r: (usize, usize))
    requires
        i <= j <= b@.len(),
    ensures
        r.0 as int == spec_trim_l(b@, i as int, j as int),
        r.1 as int == spec_trim_r(b@, r.0 as int, j as int),
        r.0 <= r.1 <= j,
{
    proof {
        lemma_trim(b@, i as int, j as int);
    }
    let mut a = i;
    while a < j && is_ws_exec(b[a])
        invariant
            i <= a <= j <= b@.len(),
            spec_trim_l(b@, i as int, j as int) == spec_trim_l(b@, a as int, j as int),
        decreases j - a,
    {
        a += 1;
    }
    let mut z = j;
    while a < z && is_ws_exec(b[z - 1])
        invariant
            a <= z <= j <= b@.len(),
            spec_trim_r(b@, a as int, j as int) == spec_trim_r(b@, a as int, z as int),
        decreases z - a,
    {
        z -= 1;
    }
    (a, z)
}

/// `spec_begin(b[a..z))`: the label's range.
fn begin(b: &[u8], a: usize, z: usize) -> (r: Option<(usize, usize)>)
    requires
        a <= z <= b@.len(),
    ensures
        match r {
            None => spec_begin(b@.subrange(a as int, z as int)) is None,
            Some((s, e)) => spec_begin(b@.subrange(a as int, z as int)) == Some(b@.subrange(s as int, e as int))
                && a <= s <= e <= z,
        },
{
    if z - a < 16 {
        return None;
    }
    let pre: [u8; 11] = [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32];
    let ds: [u8; 5] = [45, 45, 45, 45, 45];
    let c1 = bytes_eq(b, a, a + 11, &pre).0;
    let c2 = bytes_eq(b, z - 5, z, &ds).0;
    proof {
        let line = b@.subrange(a as int, z as int);
        assert(pre@ =~= begin_pre());
        assert(ds@ =~= dashes());
        assert(line.subrange(0, 11) =~= b@.subrange(a as int, a + 11));
        assert(line.subrange(line.len() - 5, line.len() as int) =~= b@.subrange(z as int - 5, z as int));
    }
    if !c1 || !c2 {
        return None;
    }
    let mut k = a + 11;
    while k < z - 5
        invariant
            a + 11 <= k <= z - 5,
            z <= b@.len(),
            forall|m: int| a + 11 <= m < k ==> 0x20 <= #[trigger] b@[m] <= 0x7e,
        decreases z - k,
    {
        if b[k] < 0x20 || b[k] > 0x7e {
            proof {
                let line = b@.subrange(a as int, z as int);
                let l = line.subrange(11, line.len() - 5);
                assert(l[k as int - a - 11] == b@[k as int]);
                assert(!label_ok(l));
            }
            return None;
        }
        k += 1;
    }
    proof {
        let line = b@.subrange(a as int, z as int);
        let l = line.subrange(11, line.len() - 5);
        assert(l =~= b@.subrange(a + 11, z as int - 5));
        assert forall|m: int| 0 <= m < l.len() implies 0x20 <= #[trigger] l[m] <= 0x7e by {
            assert(l[m] == b@[a + 11 + m]);
        }
    }
    Some((a + 11, z - 5))
}

/// `b[a..z) == end_line(label)`.
fn is_end(b: &[u8], a: usize, z: usize, label: &[u8]) -> (r: bool)
    requires
        a <= z <= b@.len(),
    ensures
        r == (b@.subrange(a as int, z as int) == end_line(label@)),
{
    if z - a < 14 || z - a - 14 != label.len() {
        proof {
            assert(b@.subrange(a as int, z as int).len() != end_line(label@).len());
        }
        return false;
    }
    let pre: [u8; 9] = [45, 45, 45, 45, 45, 69, 78, 68, 32];
    let ds: [u8; 5] = [45, 45, 45, 45, 45];
    let c1 = bytes_eq(b, a, a + 9, &pre).0;
    let c2 = bytes_eq(b, a + 9, z - 5, label).0;
    let c3 = bytes_eq(b, z - 5, z, &ds).0;
    proof {
        let line = b@.subrange(a as int, z as int);
        let e = end_line(label@);
        assert(pre@ =~= end_pre());
        assert(ds@ =~= dashes());
        assert(line.len() == e.len());
        if c1 && c2 && c3 {
            assert(line =~= e);
        }
        if line == e {
            assert(end_pre().len() == 9 && dashes().len() == 5);
            assert forall|k: int| 0 <= k < label@.len() implies b@[a + 9 + k] == label@[k] by {
                assert(line[9 + k] == b@[a + 9 + k]);
                assert(e[9 + k] == label@[k]);
            }
            assert forall|k: int| 0 <= k < 5 implies b@[z - 5 + k] == dashes()[k] by {
                assert(line[line.len() - 5 + k] == b@[z - 5 + k]);
                assert(e[e.len() - 5 + k] == dashes()[k]);
            }
            assert forall|k: int| 0 <= k < 9 implies b@[a + k] == end_pre()[k] by {
                assert(line[k] == b@[a + k]);
                assert(e[k] == end_pre()[k]);
            }
            assert(b@.subrange(a as int, a + 9) =~= end_pre());
            assert(b@.subrange(a as int + 9, z as int - 5) =~= label@);
            assert(b@.subrange(z as int - 5, z as int) =~= dashes());
        }
    }
    c1 && c2 && c3
}

/// `b64_line(b[a..z))`.
fn all_b64(b: &[u8], a: usize, z: usize) -> (r: bool)
    requires
        a <= z <= b@.len(),
    ensures
        r == b64_line(b@.subrange(a as int, z as int)),
{
    let mut k = a;
    while k < z
        invariant
            a <= k <= z <= b@.len(),
            forall|m: int| a <= m < k ==> spec_val(#[trigger] b@[m]) is Some || b@[m] == 61,
        decreases z - k,
    {
        let c = b[k];
        if val(c).is_none() && c != 61 {
            proof {
                let line = b@.subrange(a as int, z as int);
                assert(line[k - a] == b@[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        let line = b@.subrange(a as int, z as int);
        assert forall|m: int| 0 <= m < line.len() implies spec_val(#[trigger] line[m]) is Some || line[m] == 61 by {
            assert(line[m] == b@[a + m]);
        }
    }
    true
}

/// `b[s..e]` as a vector.
pub fn copy(b: &[u8], s: usize, e: usize) -> (r: Vec<u8>)
    requires
        s <= e <= b@.len(),
    ensures
        r@ == b@.subrange(s as int, e as int),
{
    let mut v: Vec<u8> = Vec::with_capacity(e - s);
    let mut k = s;
    while k < e
        invariant
            s <= k <= e <= b@.len(),
            v@ == b@.subrange(s as int, k as int),
        decreases e - k,
    {
        v.push(b[k]);
        proof {
            assert(b@.subrange(s as int, k as int + 1) =~= b@.subrange(s as int, k as int).push(b@[k as int]));
        }
        k += 1;
    }
    v
}

/// `spec_pem`.
pub fn pem(b: &[u8]) -> (r: Option<Vec<PemBlock>>)
    ensures
        match r {
            None => spec_pem(b@) is None,
            Some(v) => spec_pem(b@) == Some(v.deep_view()),
        },
{
    let len = b.len();
    let mut blocks: Vec<PemBlock> = Vec::new();
    let mut inside = false;
    let mut label: Vec<u8> = Vec::new();
    let mut text: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(blocks.deep_view() =~= Seq::<SpecPemBlock>::empty());
    }
    while i < len
        invariant
            len == b@.len(),
            i <= len,
            spec_pem_from(
                b@,
                i as int,
                blocks.deep_view(),
                if inside {
                    Some((label@, text@))
                } else {
                    None
                },
            ) == spec_pem(b@),
        decreases len - i,
    {
        proof {
            lemma_eol(b@, i as int);
        }
        let j = eol(b, i);
        let (a, z) = trim(b, i, j);
        let nx = if j < len {
            j + 1
        } else {
            len
        };
        let ghost line = b@.subrange(a as int, z as int);
        if !inside {
            match begin(b, a, z) {
                Some((s, e)) => {
                    label = copy(b, s, e);
                    text = Vec::new();
                    inside = true;
                },
                None => {},
            }
        } else if is_end(b, a, z, label.as_slice()) {
            match b64(text.as_slice()) {
                None => return None,
                Some(d) => {
                    let ghost old_blocks = blocks.deep_view();
                    let ghost sb = SpecPemBlock { label: label@, der: d@ };
                    blocks.push(PemBlock { label, der: d });
                    label = Vec::new();
                    proof {
                        assert(blocks.deep_view() =~= old_blocks.push(sb));
                    }
                    text = Vec::new();
                    inside = false;
                },
            }
        } else if a == z {
        } else if all_b64(b, a, z) {
            let mut k = a;
            let ghost text0 = text@;
            while k < z
                invariant
                    a <= k <= z <= b@.len(),
                    text@ == text0 + b@.subrange(a as int, k as int),
                decreases z - k,
            {
                text.push(b[k]);
                proof {
                    assert(b@.subrange(a as int, k as int + 1) =~= b@.subrange(a as int, k as int).push(
                        b@[k as int],
                    ));
                }
                k += 1;
            }
        } else {
            return None;
        }
        i = nx;
    }
    if inside {
        None
    } else {
        Some(blocks)
    }
}

} // verus!
