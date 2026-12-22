//! CREATE INDEX and DROP INDEX on the map: the table's schema and the entries of its rows, in one go.
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::at_table;
#[cfg(verus_only)]
use crate::codec::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::scan::lemma_scan_start;
use crate::schema::*;
use crate::sem::*;
use crate::slots::*;
#[cfg(verus_only)]
use crate::sort::*;
use crate::store::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The entries of all rows in the index `x`, which the table may or may not have.
fn all_spots<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, x: &Index, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Vec<(Vec<u8>, Vec<u8>)>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < sc@.cols.len(),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: db[n].rows.len() + 1, ..free_of_charge() }, db[n].rows.len(), r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(ks) => ready(*final(m), db) && final(m).view() == old(m).view() && spotsv(ks@) == rows_spots(n, sc@, x@, db[n].rows),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(scan_at);
    hide(ix_spot);
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let ghost b0 = m.work();
    let ghost w = rows_spots(n, sc@, x@, rs);
    let ih = ix_head_exec(hd, &x.name, Ghost(n));
    let mut from = copy_bytes(hd.as_slice());
    let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    proof {
        let i = lemma_scan_start(db, n, Seq::empty(), rs.len() as int);
        assert(enc_vals(Seq::<SVal>::empty()) =~= Seq::<u8>::empty());
        assert(row_key(n, Seq::empty()) =~= hd@);
        assert(from@ == row_key(n, Seq::empty()));
        if i > 0 {
            assert(row_cmp(Seq::empty(), key_of(sc@, rs[0])) != Ordering::Greater);
        }
        assert(i == 0) by {
            reveal(scan_at);
        }
        assert(scan_at(db, n, row_key(n, Seq::empty()), 0));
    }
    loop
        invariant_except_break
            m.work().reads == b0.reads + out@.len(),
        invariant
            b0 == old(m).work(),
            m.work().writes == b0.writes,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held + out@.len(),
            b0.peak <= m.work().peak <= most(b0.peak, b0.held + out@.len()),
            ready(*m, db),
            db_wf(db),
            m.base() == old(m).base(),
            m.view() == view0,
            at_table(db, n, sc@, hd@),
            forall|i: int| 0 <= i < x@.cols.len() ==> #[trigger] x@.cols[i] < sc@.cols.len(),
            ih@ == ix_head(n, x@.name),
            rs == db[n].rows,
            w == rows_spots(n, sc@, x@, rs),
            out@.len() <= rs.len(),
            scan_at(db, n, from@, out@.len() as int),
            forall|i: int| 0 <= i < out@.len() ==> spotv(#[trigger] out@[i]) == w[i],
        ensures
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            out@.len() == rs.len(),
            m.work().reads == b0.reads + rs.len() + 1,
            forall|i: int| 0 <= i < out@.len() ==> spotv(#[trigger] out@[i]) == w[i],
        decreases rs.len() - out@.len(),
    {
        let ghost i = out@.len() as int;
        match next_row(m, hd, &from, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => break,
            Ok(Some((k, r))) => {
                proof {
                    lemma_scan_next(db, n, i);
                }
                out.push(ix_spot_exec(&ih, sc, x, &r, Ghost(n)));
                m.hold(Ghost(1));
                from = k;
                let ghost k0 = from@;
                from.push(0);
                assert(from@ =~= k0 + seq![0u8]);
            },
        }
    }
    assert(spotsv(out@) =~= w);
    Ok(out)
}

/// Gives the table the index `x`.
pub fn add_index<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: Schema, x: Index, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, name@, sc@, head(true, name@)),
        idx_wf(sc@.idx.push(x@), sc@.cols.len()),
    ensures
        spent(old(m).work(), final(m).work(), index_cost(db[name@]), 0, r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), with_idx(db, name@, sc@.idx.push(x@))),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    let ghost n = name@;
    let ghost idx2 = sc@.idx.push(x@);
    let ghost sc0 = sc@;
    let hd = head_exec(true, name);
    assert(idx2[sc@.idx.len() as int] == x@);
    let ks = all_spots(m, &hd, &sc, &x, Ghost(n), Ghost(db))?;
    let mut sc = sc;
    sc.idx.push(x);
    assert(sc@.idx =~= idx2);
    proof {
        lemma_store_index(m.view(), db, n, x@);
    }
    let key = head_exec(false, name);
    let val = encode_schema(&sc);
    m.put(key.as_slice(), val.as_slice())?;
    assert(spotsv(ks@).len() == ks@.len());
    set_spots(m, &ks, true, Ghost(known_spots(db)))?;
    m.free(Ghost(ks@.len()));
    Ok(())
}

/// Takes the `i`-th index from the table.
pub fn remove_index<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: Schema, i: usize, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, name@, sc@, head(true, name@)),
        i < sc@.idx.len(),
    ensures
        spent(old(m).work(), final(m).work(), index_cost(db[name@]), 0, r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), with_idx(db, name@, sc@.idx.remove(i as int))),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    let ghost n = name@;
    let ghost idx2 = sc@.idx.remove(i as int);
    let hd = head_exec(true, name);
    assert forall|k: int| 0 <= k < sc.idx@[i as int]@.cols.len() implies #[trigger] sc.idx@[i as int]@.cols[k] < sc@.cols.len() by {
        assert(sc@.idx[i as int].cols[k] < sc@.cols.len());
    }
    let ks = all_spots(m, &hd, &sc, &sc.idx[i], Ghost(n), Ghost(db))?;
    proof {
        lemma_unstore_index(m.view(), db, n, i as int);
        lemma_remove_idx(sc@.idx, i as int, sc@.cols.len());
    }
    let mut sc = sc;
    sc.idx.remove(i);
    assert(sc@.idx =~= idx2);
    let key = head_exec(false, name);
    let val = encode_schema(&sc);
    m.put(key.as_slice(), val.as_slice())?;
    assert(spotsv(ks@).len() == ks@.len());
    set_spots(m, &ks, false, Ghost(known_spots(db)))?;
    m.free(Ghost(ks@.len()));
    Ok(())
}

} // verus!
