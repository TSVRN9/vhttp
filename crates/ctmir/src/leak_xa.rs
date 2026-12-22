//! **The check of a certificate, by running code**: cells, regions and typed copies. Each fn answers only for what `leak_ct` says; `None` and
//! `false` refuse, and prove nothing.
use crate::eval_tab::*;
#[cfg(verus_keep_ghost)]
use crate::leak_cp::*;
use crate::leak_ct::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
use crate::sem_eff_okx::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xt::x_tag_at;
use vstd::prelude::*;

verus! {

pub type Cv = Vec<Cell>;

// ------------------------------------------------------------------ cells

pub fn x_pdeq(a: &Pd, b: &Pd) -> (r: bool) ensures r == (*a == *b) { a.reg == b.reg && a.lo == b.lo && a.hi == b.hi && a.st == b.st }

pub fn x_ceq(a: &Cell, b: &Cell) -> (r: bool) ensures r == (*a == *b) {
    match (a, b) {
        (Cell::N, Cell::N) | (Cell::W, Cell::W) | (Cell::S, Cell::S) => true,
        (Cell::P(d, j), Cell::P(e, k)) => x_pdeq(d, e) && *j == *k,
        (Cell::K(x), Cell::K(y)) => *x == *y,
        _ => false,
    }
}

pub fn x_isn(c: &Cell) -> (r: bool) ensures r == isn(*c) { matches!(c, Cell::N | Cell::K(_)) }

pub fn x_cseq(a: &Cv, b: &Cv) -> (r: bool) ensures r == (a@ == b@) {
    if a.len() != b.len() { return false; }
    for i in 0..a.len()
        invariant a@.len() == b@.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
    {
        if !x_ceq(&a[i], &b[i]) { return false; }
    }
    assert(a@ =~= b@);
    true
}

pub fn x_fill(c: Cell, n: usize) -> (r: Cv) ensures r@ == fill(c, n as nat) {
    let mut v: Cv = Vec::with_capacity(n);
    for i in 0..n
        invariant v@.len() == i, forall|j: int| 0 <= j < i ==> v@[j] == c,
    {
        v.push(c);
    }
    assert(v@ =~= fill(c, n as nat));
    v
}

pub fn x_pw(d: Pd) -> (r: Cv) ensures r@ == pw(d) {
    if d.reg == 0 { return x_fill(Cell::W, 8); }
    let mut v: Cv = Vec::with_capacity(8);
    for i in 0..8usize
        invariant v@.len() == i, forall|j: int| 0 <= j < i ==> v@[j] == Cell::P(d, j as u8),
    {
        v.push(Cell::P(d, i as u8));
    }
    assert(v@ =~= pw(d));
    v
}

pub fn x_full(l: &Cv, w: usize, d: &Pd) -> (r: bool) ensures r == full(l@, w as int, *d) {
    if w > l.len() || l.len() - w < 8 { return false; }
    #[allow(unused_variables)] // bounds the loop's sums
    let len = l.len();
    for j in 0..8usize
        invariant w + 8 <= len, len == l@.len(), forall|i: int| 0 <= i < j ==> #[trigger] l@[w + i] == Cell::P(*d, i as u8),
    {
        if !x_ceq(&l[w + j], &Cell::P(*d, j as u8)) { assert(l@[w + j as int] != Cell::P(*d, j as u8)); return false; }
    }
    true
}

pub fn x_whole(l: &Cv, i: usize) -> (r: bool)
    requires i < l@.len(),
    ensures r == whole(l@, i as int),
{
    match &l[i] { Cell::P(d, k) => *k < 8 && i >= *k as usize && x_full(l, i - *k as usize, d), _ => true }
}

pub fn x_wf(l: &Cv) -> (r: bool) ensures r == wf(l@) {
    for i in 0..l.len()
        invariant forall|j: int| 0 <= j < i ==> #[trigger] whole(l@, j),
    {
        if !x_whole(l, i) { return false; }
    }
    true
}

pub fn x_mend(l: &Cv) -> (r: Cv) ensures r@ == mend(l@) {
    let mut v: Cv = Vec::with_capacity(l.len());
    for i in 0..l.len()
        invariant v@.len() == i, forall|j: int| 0 <= j < i ==> v@[j] == mend(l@)[j],
    {
        if x_whole(l, i) { v.push(l[i]); } else { v.push(Cell::S); }
    }
    assert(v@ =~= mend(l@));
    v
}

pub fn x_nos(l: &Cv) -> (r: bool) ensures r == nos(l@) {
    for i in 0..l.len()
        invariant forall|j: int| 0 <= j < i ==> !((#[trigger] l@[j]) is S),
    {
        if matches!(l[i], Cell::S) { return false; }
    }
    true
}

pub fn x_nok(l: &Cv) -> (r: bool) ensures r == nok(l@) {
    for i in 0..l.len()
        invariant forall|j: int| 0 <= j < i ==> !((#[trigger] l@[j]) is K),
    {
        if matches!(l[i], Cell::K(_)) { return false; }
    }
    true
}

pub fn x_allk(l: &Cv) -> (r: bool) ensures r == allk(l@) {
    for i in 0..l.len()
        invariant forall|j: int| 0 <= j < i ==> (#[trigger] l@[j]) is K,
    {
        if !matches!(l[i], Cell::K(_)) { return false; }
    }
    true
}

pub fn x_alnn(l: &Cv) -> (r: bool) ensures r == alnn(l@) {
    for i in 0..l.len()
        invariant forall|j: int| 0 <= j < i ==> isn(#[trigger] l@[j]),
    {
        if !x_isn(&l[i]) { return false; }
    }
    true
}

pub fn x_pubw(l: &Cv) -> (r: bool) ensures r == pubw(l@) {
    for i in 0..l.len()
        invariant forall|j: int| 0 <= j < i ==> isn(#[trigger] l@[j]) || l@[j] is W,
    {
        if !matches!(l[i], Cell::N | Cell::K(_) | Cell::W) { return false; }
    }
    true
}

pub fn x_csub(l: &Cv, o: usize, n: usize) -> (r: Cv)
    requires o + n <= l@.len(),
    ensures r@ == csub(l@, o as nat, n as nat),
{
    let mut v: Cv = Vec::with_capacity(n);
    #[allow(unused_variables)] // bounds the loop's sums
    let len = l.len();
    for i in 0..n
        invariant v@.len() == i, o + n <= len, len == l@.len(), forall|j: int| 0 <= j < i ==> v@[j] == l@[o + j],
    {
        v.push(l[o + i]);
    }
    assert(v@ =~= csub(l@, o as nat, n as nat));
    v
}

pub fn x_app(mut a: Cv, b: &Cv) -> (r: Cv) ensures r@ == a@ + b@ {
    let ghost a0 = a@;
    for i in 0..b.len()
        invariant a@ == a0 + b@.take(i as int),
    {
        a.push(b[i]);
        assert(a@ =~= a0 + b@.take(i + 1));
    }
    assert(b@.take(b@.len() as int) =~= b@);
    a
}

pub fn x_cjoin(c: &Cell, d: &Cell) -> (r: Cell) ensures r == cjoin(*c, *d) {
    if x_ceq(c, d) { *c } else if x_isn(d) { if x_isn(c) { Cell::N } else { *c } } else if x_isn(c) { *d } else { Cell::S }
}

pub proof fn lemma_cput(a: Cs, o: nat, v: Cs)
    requires
        nok(a),
    ensures
        cput(a, o, v).len() == a.len(),
        nok(cput(a, o, v)),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] cput(a, o, v)[i] == if o <= i < o + v.len() { cjoin(a[i], v[i - o]) } else { a[i] },
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] cput(a, o, v)[i] == if o <= i < o + v.len() { cjoin(a[i], v[i - o]) } else { a[i] } by { assert(!(a[i] is K)); }
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] cput(a, o, v)[i]) is K) by { assert(!(a[i] is K)); }
}

/// `v` joined to `a` from `o`: only the bytes under `v` change.
pub fn x_cput(a: &mut Cv, o: usize, v: &Cv)
    requires
        nok(old(a)@),
        o + v@.len() <= old(a)@.len(),
    ensures
        final(a)@ == cput(old(a)@, o as nat, v@),
        nok(final(a)@),
{
    let ghost a0 = a@;
    proof { lemma_cput(a0, o as nat, v@); }
    #[allow(unused_variables)] // bounds the loop's sums
    let len = a.len();
    for i in 0..v.len()
        invariant
            a@.len() == a0.len(),
            len == a0.len(),
            o + v@.len() <= len,
            forall|j: int| 0 <= j < a0.len() ==> #[trigger] a@[j] == if o <= j < o + i { cjoin(a0[j], v@[j - o]) } else { a0[j] },
    {
        let c = x_cjoin(&a[o + i], &v[i]);
        a.set(o + i, c);
    }
    assert(a@ =~= cput(a0, o as nat, v@));
}

pub fn x_cjoins(a: &mut Cv, b: &Cv)
    requires
        old(a)@.len() == b@.len(),
    ensures
        final(a)@ == cjoins(old(a)@, b@),
{
    let ghost a0 = a@;
    for i in 0..b.len()
        invariant
            a@.len() == a0.len(),
            b@.len() == a0.len(),
            forall|j: int| 0 <= j < a0.len() ==> #[trigger] a@[j] == if j < i { cjoin(a0[j], b@[j]) } else { a0[j] },
    {
        let c = x_cjoin(&a[i], &b[i]);
        a.set(i, c);
    }
    assert(a@ =~= cjoins(a0, b@));
}

// ------------------------------------------------------------------ typed copies

pub fn x_tint(l: &Cv) -> (r: Cv) ensures r@ == tint(l@) {
    if x_allk(l) { let v = x_csub(l, 0, l.len()); assert(v@ =~= l@); v } else { x_fill(if x_nos(l) { Cell::N } else { Cell::S }, l.len()) }
}

/// Where a word of eight pointer bytes goes.
pub fn x_ptr(l: &Cv) -> (r: Option<Pd>) ensures match r { Some(d) => l@.len() > 0 && l@[0] is P && l@ == pw(l@[0]->P_0) && d == l@[0]->P_0, None => !(l@.len() > 0 && l@[0] is P && l@ == pw(l@[0]->P_0)) } {
    if l.len() == 0 { return None; }
    match l[0] { Cell::P(d, _) => { let p = x_pw(d); if x_cseq(l, &p) { Some(d) } else { None } }, _ => None }
}

pub fn x_tword(l: &Cv) -> (r: Cv)
    requires l@.len() == 8,
    ensures r@ == tword(l@), r@.len() == 8,
{
    if x_alnn(l) { x_fill(Cell::N, l.len()) } else if x_pubw(l) { x_fill(Cell::W, l.len()) } else if x_ptr(l).is_some() { let v = x_csub(l, 0, 8); assert(v@ =~= l@); v } else { x_fill(Cell::S, l.len()) }
}

pub fn x_tag_nos(cx: &Cx, t: Ty, l: &Cv) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == tag_nos(*cx.m, t, l@),
{
    match t_layout(cx.m, cx.tb, t) {
        Some(y) => match x_tag_at(y) { Some((o, n, _)) => if o <= l.len() && n <= l.len() - o { x_nos(&x_csub(l, o, n)) } else { true }, None => true },
        None => true,
    }
}

/// **The cells of a typed copy.**
pub fn x_tc(cx: &Cx, t: Ty, l: &Cv, fuel: usize) -> (r: Option<Cv>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> tc(*cx.m, t, l@, fuel as nat) == Some(v@) && v@.len() == l@.len(),
    decreases fuel, 0nat,
{
    if fuel == 0 { return Some(x_fill(Cell::S, l.len())); }
    let (n, _) = x_szal(cx, t)?;
    let k = t_rigid(cx.m, cx.tb, t)?;
    if n != l.len() { return Some(x_fill(Cell::S, l.len())); }
    if x_prim(cx, t).is_some() { return Some(x_tint(l)); }
    match k {
        RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) => if n == 8 { Some(x_tword(l)) } else if n == 16 { let a = x_tword(&x_csub(l, 0, 8)); let b = x_tword(&x_csub(l, 8, 8)); Some(x_app(a, &b)) } else { None },
        RigidTy::Pat(base, _) => x_tc(cx, *base, l, fuel - 1),
        RigidTy::Array(_, _) => { let (e, z) = x_elem(cx, t)?; let c = x_arr_len(cx, t)?; let v = x_tc_elems(cx, e, z, l, fuel - 1, c)?; Some(x_mend(&v)) },
        RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
            let ts = x_fld_tys(cx, t, 0)?;
            let y = t_layout(cx.m, cx.tb, t)?;
            let os = x_offs_of(&y.fields)?;
            if ts.len() != os.len() { return None; }
            let v = x_tc_flds(cx, ts, os, l, fuel - 1)?;
            Some(x_mend(&v))
        },
        RigidTy::Adt(_, _) => {
            let row = t_adt_row(cx.m, cx.tb, t)?;
            if matches!(row.kind, AdtKind::Union) { return Some(x_mend(l)); }
            if !x_tag_nos(cx, t, l) { return None; }
            let v = x_tc_vars(cx, t, l, fuel - 1, row.variants.len())?;
            Some(x_mend(&v))
        },
        _ => Some(x_fill(Cell::S, l.len())),
    }
}

fn x_tc_vars(cx: &Cx, t: Ty, l: &Cv, fuel: usize, n: usize) -> (r: Option<Cv>)
    requires cx_ok(*cx), layout(*cx.m, t) is Some,
    ensures r matches Some(v) ==> tc_vars(*cx.m, t, l@, fuel as nat, n as nat) == Some(v@) && v@.len() == l@.len(),
    decreases fuel, 2nat,
{
    let mut a = x_fill(Cell::N, l.len());
    let y = t_layout(cx.m, cx.tb, t)?;
    for i in 0..n
        invariant cx_ok(*cx), layout(*cx.m, t) == Some(*y), tc_vars(*cx.m, t, l@, fuel as nat, i as nat) == Some(a@), a@.len() == l@.len(),
    {
        if let (Some(ts), Some(os)) = (x_fld_tys(cx, t, i), x_var_offs(y, i)) {
            if ts.len() == os.len() { let b = x_tc_flds(cx, ts, os, l, fuel)?; x_cjoins(&mut a, &b); }
        }
    }
    Some(a)
}

fn x_tc_flds(cx: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, l: &Cv, fuel: usize) -> (r: Option<Cv>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> tc_flds(*cx.m, ts@, os@, l@, fuel as nat, ts@.len()) == Some(v@) && v@.len() == l@.len(),
    decreases fuel, 1nat,
{
    let mut a = x_fill(Cell::N, l.len());
    for i in 0..ts.len()
        invariant cx_ok(*cx), tc_flds(*cx.m, ts@, os@, l@, fuel as nat, i as nat) == Some(a@), a@.len() == l@.len(), nok(a@),
    {
        if let (Some(o), Some((z, _))) = (x_off_at(os, i), x_szal(cx, ts[i])) {
            if o <= l.len() && z <= l.len() - o { let v = x_tc(cx, ts[i], &x_csub(l, o, z), fuel)?; x_cput(&mut a, o, &v); }
        }
    }
    Some(a)
}

fn x_tc_elems(cx: &Cx, e: Ty, z: usize, l: &Cv, fuel: usize, n: u64) -> (r: Option<Cv>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> tc_elems(*cx.m, e, z as nat, l@, fuel as nat, n as nat) == Some(v@) && v@.len() == l@.len(),
    decreases fuel, 1nat,
{
    let mut a = x_fill(Cell::N, l.len());
    let mut o: usize = 0;
    let mut i: u64 = 0;
    while i < n
        invariant cx_ok(*cx), i <= n, o as nat == i as nat * z as nat, o <= l@.len(), tc_elems(*cx.m, e, z as nat, l@, fuel as nat, i as nat) == Some(a@), a@.len() == l@.len(), nok(a@),
        decreases n - i,
    {
        // elements past the value's end: refused, not skipped one by one
        if z > l.len() - o { return None; }
        proof { assert((i + 1) * z == i * z + z) by (nonlinear_arith); }
        let v = x_tc(cx, e, &x_csub(l, o, z), fuel)?;
        x_cput(&mut a, o, &v);
        o += z;
        i += 1;
    }
    Some(a)
}

} // verus!
