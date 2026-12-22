//! Schemas in code, and CREATE TABLE's part of the binder.
use crate::ast::*;
#[cfg(verus_only)]
use crate::eval::rv;
use crate::lex::same;
use crate::sem::*;
use crate::val::*;
use crate::values::Values;
use vstd::prelude::*;

verus! {

pub struct Col {
    pub name: Vec<u8>,
    pub ty: Ty,
    pub not_null: bool,
    pub default: Value,
}

impl View for Col {
    type V = SCol;

    open spec fn view(&self) -> SCol {
        SCol { name: self.name@, ty: self.ty, not_null: self.not_null, default: self.default@ }
    }
}

/// `sem::SIndex`
pub struct Index {
    pub name: Vec<u8>,
    pub cols: Vec<usize>,
    pub uniq: bool,
}

impl View for Index {
    type V = SIndex;

    open spec fn view(&self) -> SIndex {
        SIndex { name: self.name@, cols: self.cols@, uniq: self.uniq }
    }
}

pub open spec fn idxv(s: Seq<Index>) -> Seq<SIndex> {
    s.map_values(|x: Index| x@)
}

/// An expression in a schema: it has no list of values, which would belong to one statement.
pub type CExpr = RExpr<Vec<u8>, &'static Values>;

pub open spec fn cexprs(s: Seq<CExpr>) -> Seq<SRExpr> {
    s.map_values(|e: CExpr| rv(e))
}

pub struct Link {
    pub table: Vec<u8>,
    pub cols: Vec<usize>,
}

impl View for Link {
    type V = SLink;

    open spec fn view(&self) -> SLink {
        SLink { table: self.table@, cols: self.cols@ }
    }
}

pub open spec fn linksv(s: Seq<Link>) -> Seq<SLink> {
    s.map_values(|x: Link| x@)
}

pub struct Schema {
    pub cols: Vec<Col>,
    pub pk: Vec<usize>,
    pub idx: Vec<Index>,
    pub checks: Vec<CExpr>,
    pub links: Vec<Link>,
    pub kids: Vec<Vec<u8>>,
}

pub open spec fn colsv(s: Seq<Col>) -> Seq<SCol> {
    s.map_values(|c: Col| c@)
}

impl View for Schema {
    type V = SSchema;

    open spec fn view(&self) -> SSchema {
        SSchema {
            cols: colsv(self.cols@),
            pk: self.pk@,
            idx: idxv(self.idx@),
            checks: cexprs(self.checks@),
            links: linksv(self.links@),
            kids: names(self.kids@),
        }
    }
}

pub struct ScopeCol {
    pub table: Vec<u8>,
    pub name: Vec<u8>,
    pub ty: Ty,
    pub not_null: bool,
    pub default: Value,
}

impl View for ScopeCol {
    type V = SScopeCol;

    open spec fn view(&self) -> SScopeCol {
        SScopeCol { table: self.table@, col: SCol { name: self.name@, ty: self.ty, not_null: self.not_null, default: self.default@ } }
    }
}

pub open spec fn scopev(s: Seq<ScopeCol>) -> Scope {
    s.map_values(|c: ScopeCol| c@)
}

/// Appends the columns of table `t`.
pub fn push_scope(out: &mut Vec<ScopeCol>, t: &Vec<u8>, cols: &Vec<Col>)
    ensures
        scopev(final(out)@) == scopev(old(out)@) + scope_of(t@, colsv(cols@)),
{
    let mut i = 0;
    let ghost o = scopev(out@);
    let ghost w = scope_of(t@, colsv(cols@));
    assert(scopev(out@) =~= o + w.take(0));
    while i < cols.len()
        invariant
            i <= cols@.len(),
            w == scope_of(t@, colsv(cols@)),
            scopev(out@) == o + w.take(i as int),
        decreases cols@.len() - i,
    {
        let c = &cols[i];
        let ghost prev = out@;
        let x = ScopeCol { table: copy_bytes(t.as_slice()), name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: c.not_null, default: c.default.copy() };
        out.push(x);
        assert(x@ == w[i as int]);
        assert(scopev(out@) =~= scopev(prev).push(x@));
        assert(w.take(i + 1) =~= w.take(i as int).push(w[i as int]));
        assert(scopev(out@) =~= o + w.take(i + 1));
        i += 1;
    }
    assert(w.take(i as int) =~= w);
}

fn find_col_exec(sc: &Vec<ScopeCol>, q: Option<&Vec<u8>>, n: &Vec<u8>, from: usize) -> (r: Option<usize>)
    ensures
        match r {
            Some(j) => j < sc@.len() && find_col(scopev(sc@), match q {
                Some(t) => Some(t@),
                None => None,
            }, n@, from as int) == Some(j as int),
            None => find_col(scopev(sc@), match q {
                Some(t) => Some(t@),
                None => None,
            }, n@, from as int) is None,
        },
{
    let ghost sq = match q {
        Some(t) => Some(t@),
        None => None,
    };
    let mut i = from;
    while i < sc.len()
        invariant
            sq == match q {
                Some(t) => Some(t@),
                None => None,
            },
            find_col(scopev(sc@), sq, n@, from as int) == find_col(scopev(sc@), sq, n@, i as int),
        decreases sc@.len() - i,
    {
        let c = &sc[i];
        assert(scopev(sc@)[i as int] == c@);
        if same(c.name.as_slice(), n.as_slice()) && match q {
            Some(t) => same(c.table.as_slice(), t.as_slice()),
            None => true,
        } {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub open spec fn orefv(q: Option<&Vec<u8>>) -> Option<Name> {
    match q {
        Some(t) => Some(t@),
        None => None,
    }
}

pub fn resolve_exec(sc: &Vec<ScopeCol>, q: Option<&Vec<u8>>, n: &Vec<u8>) -> (r: Result<usize, SqlErr>)
    ensures
        match r {
            Ok(i) => i < sc@.len() && resolve(scopev(sc@), orefv(q), n@) == Ok::<int, SqlErr>(i as int),
            Err(e) => resolve(scopev(sc@), orefv(q), n@) == Err::<int, SqlErr>(e),
        },
{
    let _len = sc.len(); // brings in `sc.len() <= usize::MAX`
    match find_col_exec(sc, q, n, 0) {
        None => Err(SqlErr::NoSuchColumn),
        Some(i) => if find_col_exec(sc, q, n, i + 1).is_some() {
            Err(SqlErr::AmbiguousColumn)
        } else {
            Ok(i)
        },
    }
}

pub proof fn lemma_pos_of(s: Seq<usize>, x: usize)
    ensures
        0 <= pos_of(s, x) <= s.len(),
        pos_of(s, x) < s.len() ==> s[pos_of(s, x)] == x,
        forall|i: int| 0 <= i < pos_of(s, x) ==> s[i] != x,
        pos_of(s, x) < s.len() <==> s.contains(x),
    decreases s.len(),
{
    if s.len() > 0 && s[0] != x {
        lemma_pos_of(s.skip(1), x);
        assert forall|i: int| 0 <= i < pos_of(s, x) implies s[i] != x by {
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
        if pos_of(s, x) < s.len() {
            assert(s.skip(1)[pos_of(s, x) - 1] == x);
        }
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.skip(1)[i - 1] == x);
        }
    } else if s.len() > 0 {
        assert(s[0] == x);
    }
}

pub fn pos_of_exec(s: &Vec<usize>, x: usize) -> (r: usize)
    ensures
        r == pos_of(s@, x),
        r <= s@.len(),
{
    let mut i = 0;
    while i < s.len() && s[i] != x
        invariant
            i <= s@.len(),
            forall|j: int| 0 <= j < i ==> s@[j] != x,
        ensures
            i <= s@.len(),
            i < s@.len() ==> s@[i as int] == x,
            forall|j: int| 0 <= j < i ==> s@[j] != x,
        decreases s@.len() - i,
    {
        i += 1;
    }
    proof {
        lemma_pos_of(s@, x);
        let p = pos_of(s@, x);
        assert(!(p < i));
        assert(!(i < p));
    }
    i
}

/// Views of a list of names given by reference.
pub open spec fn rnames(s: Seq<&Vec<u8>>) -> Seq<Name> {
    s.map_values(|n: &Vec<u8>| n@)
}

proof fn lemma_bind_cols_err(sc: Scope, ns: Seq<Name>, i: int)
    requires
        0 < i <= ns.len(),
        bind_cols(sc, ns.take(i)) is Err,
    ensures
        bind_cols(sc, ns) == bind_cols(sc, ns.take(i)),
    decreases ns.len(),
{
    if i == ns.len() {
        assert(ns.take(i) =~= ns);
    } else {
        assert(ns.drop_last().take(i) =~= ns.take(i));
        lemma_bind_cols_err(sc, ns.drop_last(), i);
    }
}

pub fn bind_cols_exec(sc: &Vec<ScopeCol>, ns: &Vec<&Vec<u8>>) -> (r: Result<Vec<usize>, SqlErr>)
    ensures
        match r {
            Ok(v) => bind_cols(scopev(sc@), rnames(ns@)) == Ok::<Seq<usize>, SqlErr>(v@) && v@.len() == ns@.len() && (forall|
                i: int,
            |
                0 <= i < v@.len() ==> #[trigger] v@[i] < sc@.len()),
            Err(e) => bind_cols(scopev(sc@), rnames(ns@)) == Err::<Seq<usize>, SqlErr>(e),
        },
{
    let ghost w = rnames(ns@);
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    while i < ns.len()
        invariant
            i <= ns@.len(),
            w == rnames(ns@),
            out@.len() == i,
            forall|j: int| 0 <= j < out@.len() ==> #[trigger] out@[j] < sc@.len(),
            bind_cols(scopev(sc@), w.take(i as int)) == Ok::<Seq<usize>, SqlErr>(out@),
        decreases ns@.len() - i,
    {
        let ghost t = w.take(i + 1);
        assert(t.drop_last() =~= w.take(i as int));
        assert(t.last() == ns@[i as int]@);
        match resolve_exec(sc, None, ns[i]) {
            Err(e) => {
                proof {
                    lemma_bind_cols_err(scopev(sc@), w, i + 1);
                }
                return Err(e);
            },
            Ok(c) => {
                if pos_of_exec(&out, c) < out.len() {
                    proof {
                        lemma_bind_cols_err(scopev(sc@), w, i + 1);
                    }
                    return Err(SqlErr::DuplicateColumn);
                }
                out.push(c);
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(out)
}

// ---- indexes ----

pub proof fn lemma_ix_pos(idx: Seq<SIndex>, n: Name)
    ensures
        0 <= ix_pos(idx, n) <= idx.len(),
        ix_pos(idx, n) < idx.len() ==> idx[ix_pos(idx, n)].name == n,
        forall|i: int| 0 <= i < ix_pos(idx, n) ==> (#[trigger] idx[i]).name != n,
    decreases idx.len(),
{
    if idx.len() > 0 && idx[0].name != n {
        lemma_ix_pos(idx.skip(1), n);
        assert forall|i: int| 0 <= i < ix_pos(idx, n) implies (#[trigger] idx[i]).name != n by {
            if i > 0 {
                assert(idx.skip(1)[i - 1] == idx[i]);
            }
        }
    }
}

pub fn ix_pos_exec(idx: &Vec<Index>, n: &Vec<u8>) -> (r: usize)
    ensures
        r == ix_pos(idxv(idx@), n@),
        r <= idx@.len(),
{
    let ghost w = idxv(idx@);
    let mut i = 0;
    proof {
        lemma_ix_pos(w, n@);
    }
    while i < idx.len()
        invariant
            i <= idx@.len(),
            w == idxv(idx@),
            forall|j: int| 0 <= j < i ==> (#[trigger] w[j]).name != n@,
            0 <= ix_pos(w, n@) <= w.len(),
            ix_pos(w, n@) < w.len() ==> w[ix_pos(w, n@)].name == n@,
            forall|j: int| 0 <= j < ix_pos(w, n@) ==> (#[trigger] w[j]).name != n@,
        decreases idx@.len() - i,
    {
        assert(w[i as int].name == idx@[i as int].name@);
        if same(idx[i].name.as_slice(), n.as_slice()) {
            return i;
        }
        i += 1;
    }
    i
}

pub fn make_index_exec(sc: &Schema, table: &Vec<u8>, name: &Vec<u8>, cols: &Vec<Vec<u8>>, uniq: bool) -> (r: Result<Index, SqlErr>)
    ensures
        match r {
            Ok(x) => make_index(sc@, table@, name@, names(cols@), uniq) == Ok::<SIndex, SqlErr>(x@),
            Err(e) => make_index(sc@, table@, name@, names(cols@), uniq) == Err::<SIndex, SqlErr>(e),
        },
{
    if cols.len() == 0 {
        return Err(SqlErr::Syntax);
    }
    if name.len() > MAX_NAME {
        return Err(SqlErr::TooMany);
    }
    if ix_pos_exec(&sc.idx, name) < sc.idx.len() {
        return Err(SqlErr::IndexExists);
    }
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, table, &sc.cols);
    assert(scopev(scope@) =~= scope_of(table@, sc@.cols));
    let mut v: Vec<&Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < cols.len()
        invariant
            i <= cols@.len(),
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] v@[j]@ == cols@[j]@,
        decreases cols@.len() - i,
    {
        v.push(&cols[i]);
        i += 1;
    }
    assert(rnames(v@) =~= names(cols@));
    match bind_cols_exec(&scope, &v) {
        Err(e) => Err(e),
        Ok(cs) => Ok(Index { name: copy_bytes(name.as_slice()), cols: cs, uniq }),
    }
}

// ---- CREATE TABLE ----

pub open spec fn defsv(s: Seq<ColDef>) -> Seq<SColDef> {
    s.map_values(|x: ColDef| x@)
}

fn col_has(c: &ColDef, x: ColCon) -> (r: bool)
    ensures
        r == has_con(c@, x),
{
    list_has(&c.cons, x) || match &c.def {
        Some(d) => list_has(&d.cons, x),
        None => false,
    }
}

/// `sem::lit_val`
fn lit_val_exec(l: &Lit<Vec<u8>>, t: Ty) -> (r: Result<Value, SqlErr>)
    ensures
        ({
            let want = lit_val(
                match *l {
                    Lit::Null => Lit::Null,
                    Lit::Bool(b) => Lit::Bool(b),
                    Lit::Num(n) => Lit::Num(n),
                    Lit::Neg(n) => Lit::Neg(n),
                    Lit::Str(s) => Lit::Str(s@),
                },
                t,
            );
            match r {
                Ok(v) => want == Ok::<SVal, SqlErr>(v@),
                Err(e) => want == Err::<SVal, SqlErr>(e),
            }
        }),
{
    let max = i64::MAX as u64;
    match l {
        Lit::Null => Ok(Val::Null),
        Lit::Bool(b) => if t == Ty::Bool {
            Ok(Val::Bool(*b))
        } else {
            Err(SqlErr::WrongType)
        },
        Lit::Num(n) => if t != Ty::Int {
            Err(SqlErr::WrongType)
        } else if *n > max {
            Err(SqlErr::OutOfRange)
        } else {
            Ok(Val::Int(*n as i64))
        },
        Lit::Neg(n) => if t != Ty::Int {
            Err(SqlErr::WrongType)
        } else if *n > max + 1 {
            Err(SqlErr::OutOfRange)
        } else if *n == max + 1 {
            Ok(Val::Int(i64::MIN))
        } else {
            Ok(Val::Int(-(*n as i64)))
        },
        Lit::Str(s) => if t == Ty::Text {
            Ok(Val::Text(copy_bytes(s.as_slice())))
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

proof fn lemma_defaults_err(cols: Seq<SColDef>, i: int)
    requires
        0 <= i <= cols.len(),
        defaults(cols.take(i)) is Err,
    ensures
        defaults(cols) == defaults(cols.take(i)),
    decreases cols.len(),
{
    if i == cols.len() {
        assert(cols.take(i) =~= cols);
    } else {
        assert(cols.drop_last().take(i) =~= cols.take(i));
        lemma_defaults_err(cols.drop_last(), i);
    }
}

/// `sem::defaults`
fn defaults_exec(cols: &Vec<ColDef>) -> (r: Result<Vec<Value>, SqlErr>)
    ensures
        match r {
            Ok(v) => defaults(defsv(cols@)) == Ok::<Seq<SVal>, SqlErr>(vals(v@)) && v@.len() == cols@.len(),
            Err(e) => defaults(defsv(cols@)) == Err::<Seq<SVal>, SqlErr>(e),
        },
{
    let ghost w = defsv(cols@);
    let mut out: Vec<Value> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(vals(out@) =~= Seq::empty());
    while i < cols.len()
        invariant
            i <= cols@.len(),
            out@.len() == i,
            w == defsv(cols@),
            defaults(w.take(i as int)) == Ok::<Seq<SVal>, SqlErr>(vals(out@)),
        decreases cols@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cols@[i as int]@);
        let ghost prev = out@;
        let v = match &cols[i].def {
            None => Val::Null,
            Some(d) => match lit_val_exec(&d.lit, cols[i].ty) {
                Ok(v) => v,
                Err(e) => {
                    proof {
                        lemma_defaults_err(w, i + 1);
                    }
                    return Err(e);
                },
            },
        };
        out.push(v);
        assert(vals(out@) =~= vals(prev).push(v@));
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(out)
}

/// `sem::new_col`
pub fn new_col_exec(cols: &Vec<Col>, c: &ColDef) -> (r: Result<Col, SqlErr>)
    ensures
        match r {
            Ok(x) => new_col(colsv(cols@), c@) == Ok::<SCol, SqlErr>(x@),
            Err(e) => new_col(colsv(cols@), c@) == Err::<SCol, SqlErr>(e),
        },
{
    let ghost w = colsv(cols@);
    if cols.len() >= MAX_COLS as usize {
        return Err(SqlErr::TooMany);
    }
    let mut i = 0;
    while i < cols.len()
        invariant
            i <= cols@.len(),
            cols@.len() < MAX_COLS,
            w == colsv(cols@),
            forall|j: int| 0 <= j < i ==> (#[trigger] w[j]).name != c@.name,
        decreases cols@.len() - i,
    {
        assert(w[i as int] == cols@[i as int]@);
        if same(cols[i].name.as_slice(), c.name.as_slice()) {
            return Err(SqlErr::DuplicateColumn);
        }
        i += 1;
    }
    if col_has(c, ColCon::PrimaryKey) {
        return Err(SqlErr::PrimaryKey);
    }
    if col_has(c, ColCon::Unique) {
        return Err(SqlErr::Unique);
    }
    if crate::checks::has_check(c) {
        return Err(SqlErr::Check);
    }
    if crate::links::has_fk(c) {
        return Err(SqlErr::ForeignKey);
    }
    assert(seq![c@].drop_last() =~= Seq::empty());
    assert(seq![c@].last() == c@);
    reveal_with_fuel(defaults, 2);
    let d = match &c.def {
        None => Val::Null,
        Some(d) => match lit_val_exec(&d.lit, c.ty) {
            Ok(v) => v,
            Err(e) => return Err(e),
        },
    };
    assert(defaults(seq![c@]) == Ok::<Seq<SVal>, SqlErr>(Seq::empty().push(d@)));
    let not_null = col_has(c, ColCon::NotNull);
    Ok(Col { name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null, default: d })
}

fn list_has(cons: &Vec<ColItem>, c: ColCon) -> (r: bool)
    ensures
        r == items(cons@).contains(SColItem::Is(c)),
{
    let mut i = 0;
    while i < cons.len()
        invariant
            i <= cons@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] items(cons@)[j] != SColItem::Is(c),
        decreases cons@.len() - i,
    {
        assert(items(cons@)[i as int] == cons@[i as int]@);
        if let ColItem::Is(x) = &cons[i] {
            if *x == c {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn col_pks_exec(cols: &Vec<ColDef>) -> (r: Vec<&Vec<u8>>)
    ensures
        rnames(r@) == col_pks(defsv(cols@)),
{
    let ghost w = defsv(cols@);
    let mut out: Vec<&Vec<u8>> = Vec::new();
    let mut i = 0;
    assert(rnames(out@) =~= col_pks(w.take(0)));
    while i < cols.len()
        invariant
            i <= cols@.len(),
            w == defsv(cols@),
            rnames(out@) == col_pks(w.take(i as int)),
        decreases cols@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cols@[i as int]@);
        if col_has(&cols[i], ColCon::PrimaryKey) {
            let ghost prev = out@;
            out.push(&cols[i].name);
            assert(rnames(out@) =~= rnames(prev).push(cols@[i as int].name@));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

fn distinct_exec(cols: &Vec<ColDef>) -> (r: bool)
    ensures
        r == distinct_names(defsv(cols@)),
{
    let ghost w = defsv(cols@);
    let mut j = 0;
    while j < cols.len()
        invariant
            j <= cols@.len(),
            w == defsv(cols@),
            forall|a: int, b: int| 0 <= a < b < j ==> (#[trigger] w[a]).name != (#[trigger] w[b]).name,
        decreases cols@.len() - j,
    {
        let mut i = 0;
        while i < j
            invariant
                i <= j < cols@.len(),
                w == defsv(cols@),
                forall|a: int| 0 <= a < i ==> (#[trigger] w[a]).name != w[j as int].name,
            decreases j - i,
        {
            assert(w[i as int].name == cols@[i as int].name@);
            assert(w[j as int].name == cols@[j as int].name@);
            if same(cols[i].name.as_slice(), cols[j].name.as_slice()) {
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    true
}

pub open spec fn consv(s: Seq<TabCon>) -> Seq<STabCon> {
    s.map_values(|x: TabCon| x@)
}

/// Lists of names.
pub open spec fn lists_v(s: Seq<Vec<Vec<u8>>>) -> Seq<Seq<Name>> {
    s.map_values(|x: Vec<Vec<u8>>| names(x@))
}

fn copy_names(ns: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures
        names(r@) == names(ns@),
        r@.len() == ns@.len(),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == ns@[j]@,
        decreases ns@.len() - i,
    {
        out.push(copy_bytes(ns[i].as_slice()));
        i += 1;
    }
    assert(names(out@) =~= names(ns@));
    out
}

/// The PRIMARY KEY clauses.
fn tab_pks_exec(cons: &Vec<TabCon>) -> (r: Vec<Vec<Vec<u8>>>)
    ensures
        lists_v(r@) == tab_pks(consv(cons@)),
{
    let ghost w = consv(cons@);
    let mut out: Vec<Vec<Vec<u8>>> = Vec::new();
    let mut i = 0;
    assert(lists_v(out@) =~= tab_pks(w.take(0)));
    while i < cons.len()
        invariant
            i <= cons@.len(),
            w == consv(cons@),
            lists_v(out@) == tab_pks(w.take(i as int)),
        decreases cons@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cons@[i as int]@);
        if let TabCon::PrimaryKey(ns) = &cons[i] {
            let ghost o = lists_v(out@);
            out.push(copy_names(ns));
            assert(lists_v(out@) =~= o.push(names(ns@)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

/// The columns of each UNIQUE.
fn uniqs_exec(cols: &Vec<ColDef>, cons: &Vec<TabCon>) -> (r: Vec<Vec<Vec<u8>>>)
    ensures
        lists_v(r@) == col_uniqs(defsv(cols@)) + tab_uniqs(consv(cons@)),
{
    let ghost d = defsv(cols@);
    let mut out: Vec<Vec<Vec<u8>>> = Vec::new();
    let mut i = 0;
    assert(lists_v(out@) =~= col_uniqs(d.take(0)));
    while i < cols.len()
        invariant
            i <= cols@.len(),
            d == defsv(cols@),
            lists_v(out@) == col_uniqs(d.take(i as int)),
        decreases cols@.len() - i,
    {
        assert(d.take(i + 1).drop_last() =~= d.take(i as int));
        assert(d.take(i + 1).last() == cols@[i as int]@);
        if col_has(&cols[i], ColCon::Unique) {
            let ghost o = lists_v(out@);
            let mut one: Vec<Vec<u8>> = Vec::new();
            one.push(copy_bytes(cols[i].name.as_slice()));
            assert(names(one@) =~= seq![cols@[i as int].name@]);
            out.push(one);
            assert(lists_v(out@) =~= o.push(seq![cols@[i as int].name@]));
        }
        i += 1;
    }
    assert(d.take(i as int) =~= d);
    let ghost w = consv(cons@);
    let ghost a = lists_v(out@);
    let mut i = 0;
    assert(a + tab_uniqs(w.take(0)) =~= a);
    while i < cons.len()
        invariant
            i <= cons@.len(),
            w == consv(cons@),
            lists_v(out@) == a + tab_uniqs(w.take(i as int)),
        decreases cons@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cons@[i as int]@);
        if let TabCon::Unique(ns) = &cons[i] {
            let ghost o = lists_v(out@);
            out.push(copy_names(ns));
            assert(lists_v(out@) =~= o.push(names(ns@)));
            assert(lists_v(out@) =~= a + tab_uniqs(w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

fn decimal_exec(n: usize) -> (r: Vec<u8>)
    ensures
        r@ == decimal(n as nat),
    decreases n,
{
    if n < 10 {
        let mut v: Vec<u8> = Vec::new();
        v.push(48 + n as u8);
        assert(v@ =~= decimal(n as nat));
        v
    } else {
        let mut v = decimal_exec(n / 10);
        v.push(48 + (n % 10) as u8);
        v
    }
}

fn uniq_name_exec(n: usize) -> (r: Vec<u8>)
    ensures
        r@ == uniq_name(n as nat),
{
    let mut v = copy_bytes(b"unique_");
    let mut d = decimal_exec(n);
    v.append(&mut d);
    v
}

fn add_uniqs_exec(sc: Schema, us: &Vec<Vec<Vec<u8>>>) -> (r: Result<Schema, SqlErr>)
    ensures
        match r {
            Ok(s) => add_uniqs(sc@, lists_v(us@)) == Ok::<SSchema, SqlErr>(s@),
            Err(e) => add_uniqs(sc@, lists_v(us@)) == Err::<SSchema, SqlErr>(e),
        },
{
    let ghost w = lists_v(us@);
    let ghost s0 = sc@;
    let mut s = sc;
    let mut i = 0;
    let none: Vec<u8> = Vec::new();
    assert(none@ =~= Seq::empty());
    while i < us.len()
        invariant
            i <= us@.len(),
            none@ == Seq::<u8>::empty(),
            w == lists_v(us@),
            s0 == sc@,
            add_uniqs(s0, w.take(i as int)) == Ok::<SSchema, SqlErr>(s@),
        decreases us@.len() - i,
    {
        let ghost t = w.take(i + 1);
        assert(t.drop_last() =~= w.take(i as int));
        assert(t.last() == names(us@[i as int]@));
        let ghost b = s@;
        match make_index_exec(&s, &none, &uniq_name_exec(i + 1), &us[i], true) {
            Err(e) => {
                proof {
                    assert(add_uniqs(s0, t) == Err::<SSchema, SqlErr>(e));
                    lemma_add_uniqs_err(s0, w, i + 1);
                }
                return Err(e);
            },
            Ok(x) => {
                s.idx.push(x);
                assert(s@.idx =~= b.idx.push(x@));
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(s)
}

proof fn lemma_add_uniqs_err(sc: SSchema, us: Seq<Seq<Name>>, i: int)
    requires
        0 <= i <= us.len(),
        add_uniqs(sc, us.take(i)) is Err,
    ensures
        add_uniqs(sc, us) == add_uniqs(sc, us.take(i)),
    decreases us.len(),
{
    if i == us.len() {
        assert(us.take(i) =~= us);
    } else {
        assert(us.drop_last().take(i) =~= us.take(i));
        lemma_add_uniqs_err(sc, us.drop_last(), i);
    }
}

pub fn make_schema_exec(cols: &Vec<ColDef>, cons: &Vec<TabCon>) -> (r: Result<Schema, SqlErr>)
    ensures
        match r {
            Ok(s) => make_schema(defsv(cols@), consv(cons@)) == Ok::<SSchema, SqlErr>(s@),
            Err(e) => make_schema(defsv(cols@), consv(cons@)) == Err::<SSchema, SqlErr>(e),
        },
{
    hide(make_base);
    hide(add_uniqs);
    hide(add_checks);
    let sc = make_base_exec(cols, &tab_pks_exec(cons))?;
    let sc = add_uniqs_exec(sc, &uniqs_exec(cols, cons))?;
    crate::checks::add_checks_exec(sc, cols, cons)
}

fn make_base_exec(cols: &Vec<ColDef>, pks: &Vec<Vec<Vec<u8>>>) -> (r: Result<Schema, SqlErr>)
    ensures
        match r {
            Ok(s) => make_base(defsv(cols@), lists_v(pks@)) == Ok::<SSchema, SqlErr>(s@),
            Err(e) => make_base(defsv(cols@), lists_v(pks@)) == Err::<SSchema, SqlErr>(e),
        },
{
    if cols.len() > MAX_COLS {
        return Err(SqlErr::TooMany);
    }
    if !distinct_exec(cols) {
        return Err(SqlErr::DuplicateColumn);
    }
    let own = col_pks_exec(cols);
    assert(rnames(own@).len() == own@.len());
    assert(pks@.len() > 0 ==> lists_v(pks@)[0] == names(pks@[0]@));
    if !(own.len() == 0 && pks.len() == 1 && pks[0].len() > 0) && !(own.len() == 1 && pks.len() == 0) {
        return Err(SqlErr::PrimaryKey);
    }
    let key = if pks.len() > 0 {
        let pk = &pks[0];
        let mut v: Vec<&Vec<u8>> = Vec::new();
        let mut i = 0;
        while i < pk.len()
            invariant
                i <= pk@.len(),
                v@.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] v@[j]@ == pk@[j]@,
            decreases pk@.len() - i,
        {
            v.push(&pk[i]);
            i += 1;
        }
        assert(rnames(v@) =~= names(pk@));
        v
    } else {
        own
    };
    let ds = defaults_exec(cols)?;
    let ghost pc = plain_cols(defsv(cols@), vals(ds@));
    let mut plain: Vec<Col> = Vec::new();
    let mut i = 0;
    while i < cols.len()
        invariant
            i <= cols@.len(),
            ds@.len() == cols@.len(),
            pc == plain_cols(defsv(cols@), vals(ds@)),
            plain@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] plain@[j]@ == pc[j],
        decreases cols@.len() - i,
    {
        let c = &cols[i];
        assert(defsv(cols@)[i as int] == c@);
        plain.push(Col { name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: col_has(c, ColCon::NotNull), default: ds[i].copy() });
        i += 1;
    }
    assert(colsv(plain@) =~= pc);
    let none: Vec<u8> = Vec::new();
    let mut sc: Vec<ScopeCol> = Vec::new();
    push_scope(&mut sc, &none, &plain);
    proof {
        assert(none@ =~= Seq::empty());
        assert(scopev(sc@) =~= scope_of(Seq::empty(), pc));
    }
    let k = match bind_cols_exec(&sc, &key) {
        Err(e) => return Err(e),
        Ok(k) => k,
    };
    let mut full: Vec<Col> = Vec::new();
    let mut i = 0;
    while i < plain.len()
        invariant
            i <= plain@.len(),
            colsv(plain@) == pc,
            full@.len() == i,
            forall|j: int|
                0 <= j < i ==> #[trigger] full@[j]@ == (SCol {
                    not_null: pc[j].not_null || pos_of(k@, j as usize) < k@.len(),
                    ..pc[j]
                }),
        decreases plain@.len() - i,
    {
        let c = &plain[i];
        assert(pc[i as int] == c@);
        full.push(
            Col { name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: c.not_null || pos_of_exec(&k, i) < k.len(), default: c.default.copy() },
        );
        i += 1;
    }
    let idx: Vec<Index> = Vec::new();
    assert(idxv(idx@) =~= Seq::empty());
    let checks: Vec<CExpr> = Vec::new();
    assert(cexprs(checks@) =~= Seq::empty());
    let links: Vec<Link> = Vec::new();
    assert(linksv(links@) =~= Seq::empty());
    let kids: Vec<Vec<u8>> = Vec::new();
    assert(names(kids@) =~= Seq::empty());
    let s = Schema { cols: full, pk: k, idx, checks, links, kids };
    assert(colsv(full@) =~= Seq::new(
        pc.len(),
        |i: int| SCol { not_null: pc[i].not_null || pos_of(k@, i as usize) < k@.len(), ..pc[i] },
    ));
    Ok(s)
}

} // verus!
