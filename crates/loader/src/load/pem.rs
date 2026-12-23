//! RFC 7468 textual encoding. Line based: a line ends at LF or at the end of input, and is trimmed of SP, HTAB and CR
//! at both ends (§3: lines may be padded; CR belongs to the CRLF line ending). Outside a block every line that is not a
//! `-----BEGIN <label>-----` boundary is ignored (§2: text before and after the encapsulation boundaries is permitted).
//! Inside a block (§3) the lines are base64 text (§4 of RFC 4648 via `load::b64`) up to the matching
//! `-----END <label>-----`. Each octet is read a bounded number of times (O(d)).
use crate::load::b64::*;
use crate::load::pemshape::*;
use byteq::budget::{tick, Budget};
use byteq::drops::emptied;
use byteq::wipe::*;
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

proof fn lemma_eol_lf(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        forall|k: int| i <= k < spec_eol(b, i) ==> #[trigger] b[k] != 10,
        spec_eol(b, i) < b.len() ==> b[spec_eol(b, i)] == 10,
    decreases b.len() - i,
{
    if i < b.len() && b[i] != 10 {
        lemma_eol_lf(b, i + 1);
    }
}

proof fn lemma_trim_ws(b: Seq<u8>, a: int, j: int)
    requires
        0 <= a <= j <= b.len(),
    ensures
        forall|k: int| a <= k < spec_trim_l(b, a, j) ==> is_ws(#[trigger] b[k]),
        spec_trim_l(b, a, j) < j ==> !is_ws(b[spec_trim_l(b, a, j)]),
    decreases j - a,
{
    if a < j && is_ws(b[a]) {
        lemma_trim_ws(b, a + 1, j);
    }
}

proof fn lemma_eol_agree(x: Seq<u8>, y: Seq<u8>, i: int)
    requires
        0 <= i <= x.len(),
        x.len() == y.len(),
        forall|k: int| 0 <= k < x.len() ==> (#[trigger] x[k] == 10) == (y[k] == 10),
    ensures
        spec_eol(x, i) == spec_eol(y, i),
    decreases x.len() - i,
{
    if i < x.len() && x[i] != 10 {
        lemma_eol_agree(x, y, i + 1);
    }
}

proof fn lemma_trim_agree(x: Seq<u8>, y: Seq<u8>, a: int, j: int, z: int)
    requires
        0 <= a <= z <= j <= x.len(),
        x.len() == y.len(),
        forall|k: int| 0 <= k < x.len() ==> is_ws(#[trigger] x[k]) == is_ws(y[k]),
    ensures
        spec_trim_l(x, a, j) == spec_trim_l(y, a, j),
        spec_trim_r(x, a, z) == spec_trim_r(y, a, z),
    decreases j - a + z - a,
{
    if a < j && is_ws(x[a]) {
        lemma_trim_agree(x, y, a + 1, j, if z > a {
            z
        } else {
            a + 1
        });
    }
    if a < z && is_ws(x[z - 1]) {
        lemma_trim_agree(x, y, a, j, z - 1);
    }
}

/// The line starting at `i`: its trimmed text.
pub open spec fn line_of(b: Seq<u8>, i: int) -> Seq<u8> {
    let j = spec_eol(b, i);
    let a = spec_trim_l(b, i, j);
    let z = spec_trim_r(b, a, j);
    b.subrange(a, z)
}

/// Where the line after the one starting at `i` starts.
pub open spec fn line_nx(b: Seq<u8>, i: int) -> int {
    let j = spec_eol(b, i);
    if j < b.len() {
        j + 1
    } else {
        b.len() as int
    }
}

/// The scan reads the same on the shape as on `b` (RFC 7468 framing): the line's extent, whether it is a BEGIN
/// boundary and its label, whether it is a given END boundary, whether it is base64 text.
proof fn lemma_line_agree(b: Seq<u8>, i: int)
    requires
        0 <= i < b.len(),
        i == 0 || b[i - 1] == 10,
    ensures
        ({
            let sh = spec_pem_shape(b);
            let j = spec_eol(b, i);
            let a = spec_trim_l(b, i, j);
            let z = spec_trim_r(b, a, j);
            let sl = sh.subrange(a, z);
            let bl = b.subrange(a, z);
            &&& sh.len() == b.len()
            &&& spec_eol(sh, i) == j
            &&& spec_trim_l(sh, i, j) == a
            &&& spec_trim_r(sh, a, j) == z
            &&& i <= a <= z <= j <= b.len()
            &&& spec_begin(sl) == spec_begin(bl)
            &&& forall|l: Seq<u8>| (sl == #[trigger] end_line(l)) == (bl == end_line(l))
            &&& b64_line(sl) == b64_line(bl)
            &&& sl.len() == bl.len()
        }),
{
    let sh = spec_pem_shape(b);
    lemma_shape_pt(b);
    lemma_eol(b, i);
    let j = spec_eol(b, i);
    lemma_trim(b, i, j);
    let a = spec_trim_l(b, i, j);
    let z = spec_trim_r(b, a, j);
    lemma_eol_agree(sh, b, i);
    lemma_trim_agree(sh, b, i, j, j);
    lemma_trim_agree(sh, b, a, j, j);
    let sl = sh.subrange(a, z);
    let bl = b.subrange(a, z);
    assert forall|m: int| 0 <= m < sl.len() implies (spec_val(#[trigger] sl[m]) is Some || sl[m] == 61) == (spec_val(
        bl[m],
    ) is Some || bl[m] == 61) by {
        assert(sl[m] == sh[a + m] && bl[m] == b[a + m]);
    }
    assert(b64_line(sl) == b64_line(bl)) by {
        if b64_line(bl) {
            assert forall|m: int| 0 <= m < sl.len() implies spec_val(#[trigger] sl[m]) is Some || sl[m] == 61 by {
                assert(spec_val(bl[m]) is Some || bl[m] == 61);
            }
        }
        if b64_line(sl) {
            assert forall|m: int| 0 <= m < bl.len() implies spec_val(#[trigger] bl[m]) is Some || bl[m] == 61 by {
                assert(spec_val(sl[m]) is Some || sl[m] == 61);
            }
        }
    }
    if a < z {
        if i > 0 {
            lemma_pstate_step(b, (i - 1) as nat);
        } else {
            lemma_pstate_zero(b);
        }
        lemma_eol_lf(b, i);
        lemma_trim_ws(b, i, j);
        lemma_line(b, i, a, z);
        if b[a] != 45 {
            assert(sl[0] != 45 && bl[0] != 45);
            assert(begin_pre()[0] == 45 && end_pre()[0] == 45);
            if sl.len() >= 16 {
                assert(sl.subrange(0, 11)[0] != begin_pre()[0]);
                assert(bl.subrange(0, 11)[0] != begin_pre()[0]);
            }
            assert forall|l: Seq<u8>| (sl == #[trigger] end_line(l)) == (bl == end_line(l)) by {
                assert(end_line(l)[0] == 45);
            }
        }
    } else {
        assert forall|l: Seq<u8>| (sl == #[trigger] end_line(l)) == (bl == end_line(l)) by {
            assert(end_line(l).len() >= 14);
        }
    }
}

fn is_ws_exec(c: u8) -> (r: bool)
    ensures
        r == is_ws(c),
{
    c == 32 || c == 9 || c == 13
}

/// `spec_eol`, one unit per octet before the LF.
fn eol(b: &[u8], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
    requires
        old(bud).n() >= spec_eol(b@, i as int) - i,
        i <= b@.len(),
    ensures
        r as int == spec_eol(b@, i as int),
        old(bud).n() - final(bud).n() == r - i,
{
    let ghost b0 = bud.n();
    let mut k = i;
    while k < b.len() && b[k] != 10
        invariant
            i <= k <= b@.len(),
            spec_eol(b@, i as int) == spec_eol(b@, k as int),
            b0 == old(bud).n(),
            b0 >= spec_eol(b@, i as int) - i,
            b0 - bud.n() == k - i,
        decreases b@.len() - k,
    {
        proof {
            lemma_eol(b@, k as int + 1);
        }
        tick(Tracked(bud), 1);
        k += 1;
    }
    k
}

/// `spec_trim_l` then `spec_trim_r`: the trimmed range of `b[i..j)`, one unit per trimmed octet.
fn trim(b: &[u8], i: usize, j: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (usize, usize))
    requires
        old(bud).n() >= j - i,
        i <= j <= b@.len(),
    ensures
        r.0 as int == spec_trim_l(b@, i as int, j as int),
        r.1 as int == spec_trim_r(b@, r.0 as int, j as int),
        i <= r.0 <= r.1 <= j,
        old(bud).n() - final(bud).n() == (r.0 - i) + (j - r.1),
{
    let ghost b0 = bud.n();
    proof {
        lemma_trim(b@, i as int, j as int);
    }
    let mut a = i;
    while a < j && is_ws_exec(b[a])
        invariant
            i <= a <= j <= b@.len(),
            spec_trim_l(b@, i as int, j as int) == spec_trim_l(b@, a as int, j as int),
            b0 == old(bud).n(),
            b0 >= j - i,
            b0 - bud.n() == a - i,
        decreases j - a,
    {
        tick(Tracked(bud), 1);
        a += 1;
    }
    let mut z = j;
    while a < z && is_ws_exec(b[z - 1])
        invariant
            i <= a <= z <= j <= b@.len(),
            spec_trim_r(b@, a as int, j as int) == spec_trim_r(b@, a as int, z as int),
            b0 == old(bud).n(),
            b0 >= j - i,
            b0 - bud.n() == (a - i) + (j - z),
        decreases z - a,
    {
        tick(Tracked(bud), 1);
        z -= 1;
    }
    (a, z)
}

/// `b[s..s + c.len()) == c`, at most one unit per octet of `c`.
fn eq_at(b: &[u8], s: usize, c: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c@.len(),
        s + c@.len() <= b@.len(),
    ensures
        r == (b@.subrange(s as int, s + c@.len()) == c@),
        0 <= old(bud).n() - final(bud).n() <= c@.len(),
{
    let ghost b0 = bud.n();
    let bl = b.len();
    let mut k: usize = 0;
    while k < c.len()
        invariant
            bl == b@.len(),
            k <= c@.len(),
            s + c@.len() <= b@.len(),
            s + k <= b@.len(),
            forall|m: int| 0 <= m < k ==> b@[s + m] == #[trigger] c@[m],
            b0 == old(bud).n(),
            b0 >= c@.len(),
            b0 - bud.n() == k,
        decreases c@.len() - k,
    {
        tick(Tracked(bud), 1);
        if b[s + k] != c[k] {
            proof {
                assert(b@.subrange(s as int, s + c@.len())[k as int] != c@[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert(b@.subrange(s as int, s + c@.len()) =~= c@);
    }
    true
}

/// `spec_begin(b[a..z))`: the label's range; at most one unit per octet of the line.
fn begin(b: &[u8], a: usize, z: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(usize, usize)>)
    requires
        old(bud).n() >= z - a,
        a <= z <= b@.len(),
    ensures
        match r {
            None => spec_begin(b@.subrange(a as int, z as int)) is None,
            Some((s, e)) => spec_begin(b@.subrange(a as int, z as int)) == Some(b@.subrange(s as int, e as int))
                && a <= s <= e <= z,
        },
        0 <= old(bud).n() - final(bud).n() <= z - a,
{
    let ghost b0 = bud.n();
    if z - a < 16 {
        return None;
    }
    let pre: [u8; 11] = [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32];
    let ds: [u8; 5] = [45, 45, 45, 45, 45];
    let c1 = eq_at(b, a, &pre, Tracked(bud));
    let c2 = eq_at(b, z - 5, &ds, Tracked(bud));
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
            b0 == old(bud).n(),
            b0 >= z - a,
            0 <= b0 - bud.n() <= 16 + (k - a - 11),
        decreases z - k,
    {
        tick(Tracked(bud), 1);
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

/// `b[a..z) == end_line(label)`, at most one unit per octet of the line.
fn is_end(b: &[u8], a: usize, z: usize, label: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= z - a,
        a <= z <= b@.len(),
    ensures
        r == (b@.subrange(a as int, z as int) == end_line(label@)),
        0 <= old(bud).n() - final(bud).n() <= z - a,
{
    if z - a < 14 || z - a - 14 != label.len() {
        proof {
            assert(b@.subrange(a as int, z as int).len() != end_line(label@).len());
        }
        return false;
    }
    let pre: [u8; 9] = [45, 45, 45, 45, 45, 69, 78, 68, 32];
    let ds: [u8; 5] = [45, 45, 45, 45, 45];
    let c1 = eq_at(b, a, &pre, Tracked(bud));
    let c2 = eq_at(b, a + 9, label, Tracked(bud));
    let c3 = eq_at(b, z - 5, &ds, Tracked(bud));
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

/// `b64_line(b[a..z))`, at most one unit per octet.
fn all_b64(b: &[u8], a: usize, z: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= z - a,
        a <= z <= b@.len(),
    ensures
        r == b64_line(b@.subrange(a as int, z as int)),
        0 <= old(bud).n() - final(bud).n() <= z - a,
{
    let ghost b0 = bud.n();
    let mut k = a;
    while k < z
        invariant
            a <= k <= z <= b@.len(),
            forall|m: int| a <= m < k ==> spec_val(#[trigger] b@[m]) is Some || b@[m] == 61,
            b0 == old(bud).n(),
            b0 >= z - a,
            b0 - bud.n() == k - a,
        decreases z - k,
    {
        tick(Tracked(bud), 1);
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

/// `b[s..e]` as a vector, one unit per octet.
pub fn copy(b: &[u8], s: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(bud).n() >= e - s,
        s <= e <= b@.len(),
    ensures
        r@ == b@.subrange(s as int, e as int),
        old(bud).n() - final(bud).n() == e - s,
{
    let ghost b0 = bud.n();
    let mut v: Vec<u8> = Vec::with_capacity(e - s);
    let mut k = s;
    while k < e
        invariant
            s <= k <= e <= b@.len(),
            v@ == b@.subrange(s as int, k as int),
            b0 == old(bud).n(),
            b0 >= e - s,
            b0 - bud.n() == k - s,
        decreases e - k,
    {
        tick(Tracked(bud), 1);
        v.push(b[k]);
        proof {
            assert(b@.subrange(s as int, k as int + 1) =~= b@.subrange(s as int, k as int).push(b@[k as int]));
        }
        k += 1;
    }
    v
}

/// The octets of `b` at the ranges `rs`, in order.
pub open spec fn gather(b: Seq<u8>, rs: Seq<(usize, usize)>) -> Seq<u8>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        gather(b, rs.drop_last()) + b.subrange(rs.last().0 as int, rs.last().1 as int)
    }
}

/// The ranges' total length.
pub open spec fn tlen(rs: Seq<(usize, usize)>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        tlen(rs.drop_last()) + (rs.last().1 - rs.last().0) as nat
    }
}

pub open spec fn ranges_in(rs: Seq<(usize, usize)>, n: int) -> bool {
    forall|k: int| 0 <= k < rs.len() ==> (#[trigger] rs[k]).0 <= rs[k].1 <= n
}

proof fn lemma_gather_push(b: Seq<u8>, rs: Seq<(usize, usize)>, r: (usize, usize))
    ensures
        gather(b, rs.push(r)) == gather(b, rs) + b.subrange(r.0 as int, r.1 as int),
        tlen(rs.push(r)) == tlen(rs) + (r.1 - r.0) as nat,
{
    assert(rs.push(r).drop_last() =~= rs);
}

proof fn lemma_gather_empty(b: Seq<u8>)
    ensures
        gather(b, Seq::empty()) == Seq::<u8>::empty(),
        tlen(Seq::empty()) == 0,
{
}

/// A prefix's ranges are no longer than all of them.
proof fn lemma_tlen_upto(rs: Seq<(usize, usize)>, i: int)
    requires
        0 <= i <= rs.len(),
    ensures
        tlen(rs.take(i)) <= tlen(rs),
    decreases rs.len(),
{
    if i < rs.len() {
        lemma_tlen_upto(rs.drop_last(), i);
        assert(rs.drop_last().take(i) =~= rs.take(i));
    } else {
        assert(rs.take(i) =~= rs);
    }
}

proof fn lemma_gather_len(b: Seq<u8>, rs: Seq<(usize, usize)>)
    requires
        ranges_in(rs, b.len() as int),
    ensures
        gather(b, rs).len() == tlen(rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        assert(rs.last() == rs[rs.len() - 1]);
        lemma_gather_len(b, rs.drop_last());
    }
}

/// Appends `b[s..e)` to `v`, one unit per octet (CT: the octets are only moved).
#[ct::secret(b, v)]
#[ct::public(s, e)]
fn push_range(v: &mut Vec<u8>, b: &[u8], s: usize, e: usize, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= e - s,
        s <= e <= b@.len(),
    ensures
        final(v)@ == old(v)@ + b@.subrange(s as int, e as int),
        old(bud).n() - final(bud).n() == e - s,
{
    let ghost b0 = bud.n();
    let mut k = s;
    while k < e
        invariant
            s <= k <= e <= b@.len(),
            v@ == old(v)@ + b@.subrange(s as int, k as int),
            b0 == old(bud).n(),
            b0 >= e - s,
            b0 - bud.n() == k - s,
        decreases e - k,
    {
        tick(Tracked(bud), 1);
        v.push(b[k]);
        proof {
            assert(old(v)@ + b@.subrange(s as int, k + 1) =~= old(v)@ + b@.subrange(s as int, k as int) + seq![b@[k as int]]);
        }
        k += 1;
    }
}

/// The block text: `b` at the text lines' ranges (`gather`). A CT root (`b` secret, the ranges public): the octets are
/// only moved, two units per range and one per octet.
#[ct::secret(b)]
#[ct::public(rs)]
pub fn pem_text(b: &[u8], rs: &[(usize, usize)], Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(bud).n() >= 2 * rs@.len() + tlen(rs@),
        ranges_in(rs@, b@.len() as int),
    ensures
        r@ == gather(b@, rs@),
        old(bud).n() - final(bud).n() == 2 * rs@.len() + tlen(rs@),
{
    hide(gather);
    hide(tlen);
    let ghost b0 = bud.n();
    // the text's length first, so the buffer never grows: growing would leave freed copies no wipe reaches (tr-43)
    let mut cap: usize = 0;
    let mut k: usize = 0;
    while k < rs.len()
        invariant
            k <= rs@.len(),
            ranges_in(rs@, b@.len() as int),
            cap <= b@.len(),
            b0 == old(bud).n(),
            b0 >= 2 * rs@.len() + tlen(rs@),
            b0 - bud.n() == k,
        decreases rs@.len() - k,
    {
        tick(Tracked(bud), 1);
        let (s, e) = rs[k];
        proof {
            assert(rs@[k as int] == (s, e));
        }
        // the ranges are disjoint, so the cap is not met; it keeps the sum in range
        cap = if e - s <= b.len() - cap {
            cap + (e - s)
        } else {
            b.len()
        };
        k += 1;
    }
    let mut out: Vec<u8> = Vec::with_capacity(cap);
    let mut j: usize = 0;
    proof {
        assert(rs@.take(0) =~= Seq::<(usize, usize)>::empty());
        lemma_gather_empty(b@);
    }
    while j < rs.len()
        invariant
            j <= rs@.len(),
            ranges_in(rs@, b@.len() as int),
            out@ == gather(b@, rs@.take(j as int)),
            b0 == old(bud).n(),
            b0 >= 2 * rs@.len() + tlen(rs@),
            b0 - bud.n() == rs@.len() + j + tlen(rs@.take(j as int)),
        decreases rs@.len() - j,
    {
        let (s, e) = rs[j];
        proof {
            assert(rs@[j as int] == (s, e));
            assert(rs@.take(j + 1) =~= rs@.take(j as int).push((s, e)));
            lemma_gather_push(b@, rs@.take(j as int), (s, e));
            lemma_tlen_upto(rs@, j + 1);
        }
        tick(Tracked(bud), 1);
        push_range(&mut out, b, s, e, Tracked(bud));
        j += 1;
    }
    proof {
        assert(rs@.take(rs@.len() as int) =~= rs@);
    }
    out
}

/// The size of the blocks: per block 1, its label and its octets (what the loader holds of a PEM file).
pub open spec fn pem_out_size(bs: Seq<SpecPemBlock>) -> nat
    decreases bs.len(),
{
    if bs.len() == 0 {
        0
    } else {
        pem_out_size(bs.drop_last()) + 1 + bs.last().label.len() + bs.last().der.len()
    }
}

pub proof fn lemma_out_size_push(bs: Seq<SpecPemBlock>, x: SpecPemBlock)
    ensures
        pem_out_size(bs.push(x)) == pem_out_size(bs) + 1 + x.label.len() + x.der.len(),
{
    assert(bs.push(x).drop_last() =~= bs);
}

/// A prefix's blocks are no larger than all of them.
proof fn lemma_out_size_upto(bs: Seq<SpecPemBlock>, i: int)
    requires
        0 <= i <= bs.len(),
    ensures
        pem_out_size(bs.take(i)) <= pem_out_size(bs),
    decreases bs.len(),
{
    if i < bs.len() {
        lemma_out_size_upto(bs.drop_last(), i);
        assert(bs.drop_last().take(i) =~= bs.take(i));
    } else {
        assert(bs.take(i) =~= bs);
    }
}

/// A key buffer's octets zeroed (tr-43); one unit each.
pub fn forget(v: &mut Vec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= old(v)@.len(),
    ensures
        final(v)@ == zeroed(old(v)@.len()),
        final(bud).n() == old(bud).n() - old(v)@.len(),
{
    let n = v.len();
    let _ = wipe_prefix(v, n, Tracked(bud));
}

/// Every block's octets zeroed: a key file's blocks are its keys. One unit per block and per octet.
pub fn forget_blocks(bs: &mut Vec<PemBlock>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= pem_out_size(old(bs).deep_view()),
    ensures
        final(bs)@.len() == old(bs)@.len(),
        forall|i: int| 0 <= i < final(bs)@.len() ==> (#[trigger] final(bs)@[i]).der@ == zeroed(old(bs)@[i].der@.len()),
        0 <= old(bud).n() - final(bud).n() <= pem_out_size(old(bs).deep_view()),
{
    let ghost sb = bs.deep_view();
    let ghost b0 = bud.n();
    let mut i: usize = 0;
    proof {
        assert(sb.take(0) =~= Seq::<SpecPemBlock>::empty());
    }
    while i < bs.len()
        invariant
            i <= bs@.len(),
            bs@.len() == old(bs)@.len(),
            sb == old(bs).deep_view(),
            forall|j: int| 0 <= j < i ==> (#[trigger] bs@[j]).der@ == zeroed(old(bs)@[j].der@.len()),
            forall|j: int| i <= j < bs@.len() ==> #[trigger] bs@[j] == old(bs)@[j],
            b0 == old(bud).n(),
            b0 >= pem_out_size(sb),
            0 <= b0 - bud.n() <= pem_out_size(sb.take(i as int)),
        decreases bs@.len() - i,
    {
        proof {
            assert(sb[i as int] == old(bs)@[i as int]@);
            assert(sb.take(i + 1) =~= sb.take(i as int).push(sb[i as int]));
            lemma_out_size_push(sb.take(i as int), sb[i as int]);
            lemma_out_size_upto(sb, i + 1);
        }
        tick(Tracked(bud), 1);
        forget(&mut bs[i].der, Tracked(bud));
        i += 1;
    }
    assert(sb.take(sb.len() as int) =~= sb);
}

/// The blocks let go, one unit each.
pub fn free_blocks(bs: Vec<PemBlock>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= bs@.len(),
    ensures
        old(bud).n() - final(bud).n() == bs@.len(),
{
    let ghost b0 = bud.n();
    let mut v = bs;
    while v.len() > 0
        invariant
            b0 == old(bud).n(),
            b0 >= bs@.len(),
            v@.len() <= bs@.len(),
            b0 - bud.n() == bs@.len() - v@.len(),
        decreases v@.len(),
    {
        tick(Tracked(bud), 1);
        let _x = v.pop();
    }
    emptied(v);
}

/// What a line is to the scan.
pub enum PemLine {
    Begin(usize, usize),
    End,
    Skip,
    Text(usize, usize),
    Bad,
}

/// One line of the scan, read from the shape `sh` only (`b` ghost): the line starting at `i` and where the next
/// starts; at most three units per octet of the line.
fn pem_step(sh: &[u8], i: usize, inside: bool, label: &[u8], Ghost(b): Ghost<Seq<u8>>, Tracked(bud): Tracked<&mut Budget>) -> (r: (PemLine, usize))
    requires
        old(bud).n() >= 3 * (line_nx(b, i as int) - i),
        sh@ == spec_pem_shape(b),
        i < b.len(),
        i == 0 || b[i - 1] == 10,
    ensures
        r.1 as int == line_nx(b, i as int),
        i < r.1 <= b.len(),
        r.1 < b.len() ==> b[r.1 - 1] == 10,
        line_of(b, i as int).len() <= r.1 - i,
        0 <= old(bud).n() - final(bud).n() <= 3 * (r.1 - i),
        match r.0 {
            PemLine::Begin(s, e) => !inside && spec_begin(line_of(b, i as int)) == Some(sh@.subrange(s as int, e as int))
                && s <= e <= sh@.len(),
            PemLine::Skip => if inside {
                line_of(b, i as int) != end_line(label@) && line_of(b, i as int).len() == 0
            } else {
                spec_begin(line_of(b, i as int)) is None
            },
            PemLine::End => inside && line_of(b, i as int) == end_line(label@),
            PemLine::Text(a, z) => inside && line_of(b, i as int) != end_line(label@) && line_of(b, i as int).len() != 0
                && b64_line(line_of(b, i as int)) && line_of(b, i as int) == b.subrange(a as int, z as int) && i <= a < z
                <= r.1,
            PemLine::Bad => inside && line_of(b, i as int) != end_line(label@) && line_of(b, i as int).len() != 0
                && !b64_line(line_of(b, i as int)),
        },
{
    proof {
        lemma_line_agree(b, i as int);
        lemma_eol_lf(b, i as int);
        lemma_eol(b, i as int);
    }
    let j = eol(sh, i, Tracked(bud));
    let (a, z) = trim(sh, i, j, Tracked(bud));
    let nx = if j < sh.len() {
        j + 1
    } else {
        sh.len()
    };
    if !inside {
        match begin(sh, a, z, Tracked(bud)) {
            Some((s, e)) => (PemLine::Begin(s, e), nx),
            None => (PemLine::Skip, nx),
        }
    } else {
        if is_end(sh, a, z, label, Tracked(bud)) {
            (PemLine::End, nx)
        } else if a == z {
            (PemLine::Skip, nx)
        } else {
            if all_b64(sh, a, z, Tracked(bud)) {
                (PemLine::Text(a, z), nx)
            } else {
                (PemLine::Bad, nx)
            }
        }
    }
}

/// A block's octets, from its text lines `rs`: the text gathered, decoded, and wiped.
fn pem_block(b: &[u8], rs: &[(usize, usize)], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Vec<u8>>)
    requires
        old(bud).n() >= 3 * (rs@.len() + tlen(rs@)),
        ranges_in(rs@, b@.len() as int),
    ensures
        match r {
            None => spec_b64(gather(b@, rs@)) is None,
            Some(v) => spec_b64(gather(b@, rs@)) == Some(v@) && v@.len() <= tlen(rs@),
        },
        0 <= old(bud).n() - final(bud).n() <= 3 * (rs@.len() + tlen(rs@)),
{
    hide(spec_b64);
    hide(gather);
    hide(tlen);
    proof {
        lemma_gather_len(b@, rs@);
    }
    let mut text = pem_text(b, rs, Tracked(bud));
    let d = b64(text.as_slice(), Tracked(bud));
    forget(&mut text, Tracked(bud));
    assert(text@ == zeroed(text@.len()));
    d
}

/// A refused file's blocks, zeroed and let go.
fn drop_blocks(mut bs: Vec<PemBlock>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= pem_out_size(bs.deep_view()) + bs@.len(),
    ensures
        0 <= old(bud).n() - final(bud).n() <= pem_out_size(bs.deep_view()) + bs@.len(),
{
    forget_blocks(&mut bs, Tracked(bud));
    free_blocks(bs, Tracked(bud));
}

/// `spec_pem`, at most 12 units per octet of `b`, the decoded text's wipe and a refused file's blocks' among them. `b`'s octets, which may be secret (a private key), are read only by
/// CT roots: `pem_shape`, whose output the scan (`pem_step`) reads as public, `pem_text` (a block's text at the text
/// lines' ranges) and `b64`'s roots.
pub fn pem(b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Vec<PemBlock>>)
    requires
        old(bud).n() >= 12 * b@.len(),
    ensures
        match r {
            None => spec_pem(b@) is None,
            Some(v) => spec_pem(b@) == Some(v.deep_view()),
        },
        match r {
            None => true,
            Some(v) => pem_out_size(v.deep_view()) + v@.len() <= b@.len(),
        },
        0 <= old(bud).n() - final(bud).n() <= 12 * b@.len(),
{
    let ghost b0 = bud.n();
    let len = b.len();
    let sh = pem_shape(b, Tracked(bud));
    let mut blocks: Vec<PemBlock> = Vec::new();
    let mut inside = false;
    let mut label: Vec<u8> = Vec::new();
    let mut rs: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(blocks.deep_view() =~= Seq::<SpecPemBlock>::empty());
    }
    while i < len
        invariant
            len == b@.len(),
            sh@ == spec_pem_shape(b@),
            i <= len,
            i < len ==> (i == 0 || b@[i - 1] == 10),
            ranges_in(rs@, i as int),
            !inside ==> rs@.len() == 0,
            spec_pem_from(
                b@,
                i as int,
                blocks.deep_view(),
                if inside {
                    Some((label@, gather(b@, rs@)))
                } else {
                    None
                },
            ) == spec_pem(b@),
            b0 == old(bud).n(),
            b0 >= 12 * b@.len(),
            0 <= b0 - bud.n(),
            b0 - bud.n() + 3 * (rs@.len() + tlen(rs@)) <= len + 10 * i,
            pem_out_size(blocks.deep_view()) + blocks@.len() + (if inside {
                2 + label@.len() + tlen(rs@)
            } else {
                0
            }) <= i,
        decreases len - i,
    {
        proof {
            lemma_eol(b@, i as int);
        }
        tick(Tracked(bud), 1);
        let (st, nx) = pem_step(sh.as_slice(), i, inside, label.as_slice(), Ghost(b@), Tracked(bud));
        match st {
            PemLine::Begin(s, e) => {
                label = copy(sh.as_slice(), s, e, Tracked(bud));
                rs = Vec::new();
                inside = true;
                proof {
                    assert(gather(b@, rs@) =~= Seq::<u8>::empty());
                }
            },
            PemLine::Skip => {},
            PemLine::End => {
                match pem_block(b, rs.as_slice(), Tracked(bud)) {
                    None => {
                        drop_blocks(blocks, Tracked(bud));
                        return None;
                    },
                    Some(d) => {
                        let ghost old_blocks = blocks.deep_view();
                        let ghost sb = SpecPemBlock { label: label@, der: d@ };
                        blocks.push(PemBlock { label, der: d });
                        label = Vec::new();
                        proof {
                            assert(blocks.deep_view() =~= old_blocks.push(sb));
                            lemma_out_size_push(old_blocks, sb);
                        }
                        rs = Vec::new();
                        inside = false;
                    },
                }
            },
            PemLine::Text(a, z) => {
                let ghost r0 = rs@;
                rs.push((a, z));
                proof {
                    lemma_gather_push(b@, r0, (a, z));
                    assert(rs@ == r0.push((a, z)));
                }
            },
            PemLine::Bad => {
                drop_blocks(blocks, Tracked(bud));
                return None;
            },
        }
        i = nx;
    }
    if inside {
        drop_blocks(blocks, Tracked(bud));
        None
    } else {
        Some(blocks)
    }
}

} // verus!
