//! Schemas in code, and CREATE TABLE's part of the binder.
use crate::ast::*;
use crate::lex::same;
use crate::sem::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

pub struct Col {
    pub name: Vec<u8>,
    pub ty: Ty,
    pub not_null: bool,
}

impl View for Col {
    type V = SCol;

    open spec fn view(&self) -> SCol {
        SCol { name: self.name@, ty: self.ty, not_null: self.not_null }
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

pub struct Schema {
    pub cols: Vec<Col>,
    pub pk: Vec<usize>,
    pub idx: Vec<Index>,
}

pub open spec fn colsv(s: Seq<Col>) -> Seq<SCol> {
    s.map_values(|c: Col| c@)
}

impl View for Schema {
    type V = SSchema;

    open spec fn view(&self) -> SSchema {
        SSchema { cols: colsv(self.cols@), pk: self.pk@, idx: idxv(self.idx@) }
    }
}

pub struct ScopeCol {
    pub table: Vec<u8>,
    pub name: Vec<u8>,
    pub ty: Ty,
    pub not_null: bool,
}

impl View for ScopeCol {
    type V = SScopeCol;

    open spec fn view(&self) -> SScopeCol {
        SScopeCol { table: self.table@, col: SCol { name: self.name@, ty: self.ty, not_null: self.not_null } }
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
        let x = ScopeCol { table: copy_bytes(t.as_slice()), name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: c.not_null };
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

pub fn make_index_exec(sc: &Schema, table: &Vec<u8>, name: &Vec<u8>, cols: &Vec<Vec<u8>>) -> (r: Result<Index, SqlErr>)
    ensures
        match r {
            Ok(x) => make_index(sc@, table@, name@, names(cols@)) == Ok::<SIndex, SqlErr>(x@),
            Err(e) => make_index(sc@, table@, name@, names(cols@)) == Err::<SIndex, SqlErr>(e),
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
        Ok(cs) => Ok(Index { name: copy_bytes(name.as_slice()), cols: cs, uniq: false }),
    }
}

// ---- CREATE TABLE ----

pub open spec fn defsv(s: Seq<ColDef>) -> Seq<SColDef> {
    s.map_values(|x: ColDef| x@)
}

fn has_con(cons: &Vec<ColCon>, c: ColCon) -> (r: bool)
    ensures
        r == cons@.contains(c),
{
    let mut i = 0;
    while i < cons.len()
        invariant
            i <= cons@.len(),
            forall|j: int| 0 <= j < i ==> cons@[j] != c,
        decreases cons@.len() - i,
    {
        if cons[i] == c {
            assert(cons@[i as int] == c);
            return true;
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
        if has_con(&cols[i].cons, ColCon::PrimaryKey) {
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

pub fn make_schema_exec(cols: &Vec<ColDef>, pk: &Vec<Vec<u8>>) -> (r: Result<Schema, SqlErr>)
    ensures
        match r {
            Ok(s) => make_schema(defsv(cols@), names(pk@)) == Ok::<SSchema, SqlErr>(s@),
            Err(e) => make_schema(defsv(cols@), names(pk@)) == Err::<SSchema, SqlErr>(e),
        },
{
    if cols.len() > MAX_COLS {
        return Err(SqlErr::TooMany);
    }
    if !distinct_exec(cols) {
        return Err(SqlErr::DuplicateColumn);
    }
    let own = col_pks_exec(cols);
    if (pk.len() > 0 && own.len() != 0) || (pk.len() == 0 && own.len() != 1) {
        return Err(SqlErr::PrimaryKey);
    }
    let key = if pk.len() > 0 {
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
    let ghost pc = plain_cols(defsv(cols@));
    let mut plain: Vec<Col> = Vec::new();
    let mut i = 0;
    while i < cols.len()
        invariant
            i <= cols@.len(),
            pc == plain_cols(defsv(cols@)),
            plain@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] plain@[j]@ == pc[j],
        decreases cols@.len() - i,
    {
        let c = &cols[i];
        assert(defsv(cols@)[i as int] == c@);
        plain.push(Col { name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: has_con(&c.cons, ColCon::NotNull) });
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
            Col { name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: c.not_null || pos_of_exec(&k, i) < k.len() },
        );
        i += 1;
    }
    let idx: Vec<Index> = Vec::new();
    assert(idxv(idx@) =~= Seq::empty());
    let s = Schema { cols: full, pk: k, idx };
    assert(colsv(full@) =~= Seq::new(
        pc.len(),
        |i: int| SCol { not_null: pc[i].not_null || pos_of(k@, i as usize) < k@.len(), ..pc[i] },
    ));
    Ok(s)
}

} // verus!
