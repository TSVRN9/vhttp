//! An answer that a path's history takes in a unit of a run is one the acts count (RFC 9000 §8.2.3, row mm-rec-paths): a packet of
//! the unit has it, the address was sent its data among its newest, and no other address was (`master::counted_elsewhere`), for no
//! other path sent it (`path_heard::answers_alone`).

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{lemma_since_all, no_drop};
use crate::chal_dgram::acts_of;
use crate::chal_kept::lemma_unit_fed;
use crate::chal_live::lemma_counts_same;
use crate::exact::led_of;
use crate::lives::*;
use crate::master::*;
use crate::roads::{heard_alone, lemma_new_from, lemma_plains_told, open_slot, plains};
use crate::theorem::*;
use crate::woven::{lemma_wholes_upto, whole_of};
use quic::amp::AmpEv;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::asked_data;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::conn_fed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{answers_alone, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{answers_new, path_ran};
#[cfg(verus_keep_ghost)]
use quic::path::newest;
#[cfg(verus_keep_ghost)]
use quic::path::{lemma_recent_sent, recent, Paths};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;

verus! {

/// An answer in a history that answers only what was sent among the newest: one of the newest sent before it.
proof fn lemma_answer_at(t: Seq<AmpEv>, n: int)
    requires
        answers_new(t),
        0 <= n < t.len(),
        t[n] is Answered,
    ensures
        newest(asked_data(t.take(n))).contains(t[n]->Answered_0@),
    decreases t.len(),
{
    if n == t.len() - 1 {
        assert(t.take(n) =~= t.drop_last());
        assert(t.last() == t[n]);
    } else {
        let u = t.drop_last();
        assert(u[n] == t[n]);
        assert(u.take(n) =~= t.take(n));
        lemma_answer_at(u, n);
    }
}

/// Events that sent no challenge add none to those sent.
proof fn lemma_asked_same(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        tr_grew(a, b),
        forall|m: int| a.len() <= m < b.len() ==> !(#[trigger] b[m] is Asked),
    ensures
        asked_data(b) == asked_data(a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(tr_grew(a, c)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
                assert(b[i] == a[i]);
            }
        }
        assert forall|m: int| a.len() <= m < c.len() implies !(#[trigger] c[m] is Asked) by {
            assert(c[m] == b[m]);
        }
        lemma_asked_same(a, c);
        assert(!(b[b.len() - 1] is Asked));
        assert(b.last() == b[b.len() - 1]);
        reveal_with_fuel(asked_data, 2);
    }
}

/// Data among the newest sent of a path's history is what the path holds as sent among its newest.
proof fn lemma_newest_recent(ps: Paths, p: PathId, d: [u8; 8])
    requires
        ps.wf(),
        ps.has(p),
    ensures
        recent(ps.path(p), d) <==> newest(asked_data(ps.path(p).amp_trace)).contains(d@),
{
    ps.lemma_wf();
    let x = ps.path(p);
    assert(quic::path::path_ok(x));
    lemma_recent_sent(x, d);
    let s = asked_data(x.amp_trace);
    let n = newest(s);
    let low = s.len() - n.len();
    assert(n =~= s.skip(low as int));
    if n.contains(d@) {
        let j = choose|j: int| 0 <= j < n.len() && n[j] == d@;
        assert(s[low + j] == d@);
        assert(s.len() - 1 - quic::path::MAX_PAST <= low + j);
    }
    if exists|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && #[trigger] s[k] == d@ {
        let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && #[trigger] s[k] == d@;
        assert(n[k - low] == d@);
    }
}

/// A packet that `b` opened and `a`, which `b` goes on from, had not: an act past `a`'s.
pub(crate) proof fn lemma_plain_act(a: Seq<Act>, b: Seq<Act>, x: int) -> (z: int)
    requires
        a.is_prefix_of(b),
        plains(a).len() <= x < plains(b).len(),
    ensures
        a.len() <= z < b.len(),
        b[z] is Opened,
        b[z]->Opened_p == plains(b)[x],
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
        0
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        if b.last() is Opened && x == plains(c).len() {
            b.len() - 1
        } else {
            assert(plains(b)[x] == plains(c)[x]);
            let z = lemma_plain_act(a, c, x);
            assert(c[z] == b[z]);
            z
        }
    }
}

/// At a view, the packets of the life's acts are those the connection's log has.
#[verifier::spinoff_prover]
proof fn lemma_view_plains(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        plains(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == rx_pkts(run[k].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_plains_told(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k), c);
}

/// ... at the views a unit starts and ends with.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_plains(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        plains(acts_of(run, units, i, c, i)) == rx_pkts(run[i].slots[c].q.h3s.conn),
        plains(acts_of(run, units, i, c, i + 1)) == rx_pkts(run[i + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_new_from(h, cfg, run, units, i, c);
    lemma_view_plains(h, cfg, run, units, i, c);
    lemma_view_plains(h, cfg, run, units, i + 1, c);
    reveal(acts_of);
}

/// What a unit that is no transmit did to a path that took an answer in it: the path was held with the data among its newest
/// before it, and no other path had sent it; and the connection logged a packet with the answer.
#[verifier::spinoff_prover]
proof fn lemma_answer_fed(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>,
    m2: Map<PathId, Addr>, p: PathId, n: int, d: [u8; 8]) -> (k: int)
    requires
        unit_did(sa, sb, path, len, m, m2),
        sb.paths.paths.has(p),
        tr(sa.paths.paths, p).len() <= n < tr(sb.paths.paths, p).len(),
        tr(sb.paths.paths, p)[n] == AmpEv::Answered(d),
    ensures
        answer_in(sa, sb, p, d, k),
{
    let (a, b) = (sa.paths.paths, sb.paths.paths);
    reveal(answer_in);
    reveal(unit_did);
    reveal(tables_wf);
    reveal(conn_fed);
    a.lemma_wf();
    b.lemma_wf();
    let (t, u) = (tr(a, p), tr(b, p));
    assert(tr_grew(t, u));
    assert(b.ever(p));
    let y = b.path(p);
    assert(quic::path::path_ok(y));
    assert(u == y.amp_trace);
    assert(answers_new(u)) by {
        reveal(path_ran);
    }
    lemma_answer_at(u, n);
    let v = u.take(n);
    assert(tr_grew(t, v)) by {
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] v[i] == t[i] by {
            assert(u[i] == t[i]);
        }
    }
    assert forall|m: int| t.len() <= m < v.len() implies !(#[trigger] v[m] is Asked) by {
        assert(v[m] == u[m]);
        assert(!of_send(u[m]));
    }
    lemma_asked_same(t, v);
    assert(newest(asked_data(t)).contains(d@));
    if !a.ever(p) {
        assert(t == Seq::<AmpEv>::empty());
        assert(asked_data(t).len() == 0);
        assert(false);
    }
    assert(a.has(p));
    assert(t == a.path(p).amp_trace);
    lemma_newest_recent(a, p, d);
    // no other path had sent it: it would have it still
    assert forall|r: PathId| r != p && #[trigger] a.has(r) implies !recent(a.path(r), d) by {
        if recent(a.path(r), d) {
            lemma_newest_recent(a, r, d);
            assert(b.has(r));
            assert(a.ever(r) && b.ever(r));
            let (s, z) = (tr(a, r), tr(b, r));
            assert(tr_grew(s, z));
            assert(s == a.path(r).amp_trace && z == b.path(r).amp_trace);
            assert forall|m: int| s.len() <= m < z.len() implies !(#[trigger] z[m] is Asked) by {
                assert(!of_send(z[m]));
            }
            lemma_asked_same(s, z);
            lemma_newest_recent(b, r, d);
            assert(quic::path::sent_elsewhere(b, p, d));
            assert(answers_alone(a, b));
            assert(u[n] is Answered);
            assert(false);
        }
    }
    assert(u[n] is Answered);
    assert(quic::api_spec::conn_fed::backed(sb.rx_log.skip(sa.rx_log.len() as int), p, u[n]));
    let l = sb.rx_log.skip(sa.rx_log.len() as int);
    let j = choose|j: int| 0 <= j < l.len() && #[trigger] quic::api_spec::conn_fed::answers(l[j], d@);
    assert(l[j] == sb.rx_log[sa.rx_log.len() + j]);
    sa.rx_log.len() + j
}

/// Both tables are well formed. Opaque: open, it does not end beside what `conn_fed` says.
#[verifier::opaque]
pub open spec fn tables_wf(a: Paths, b: Paths) -> bool {
    a.wf() && b.wf()
}

/// The table and the addresses are of the same paths.
#[verifier::opaque]
pub open spec fn same_keys(pa: Paths, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] pa.has(q) <==> m.contains_key(q)
}

/// What the unit that took an answer did to the connection `sa` and the slot's addresses `m`, giving `sb` and `m2`.
#[verifier::opaque]
pub open spec fn unit_did(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>) -> bool {
    &&& conn_fed(sa, sb, path, len)
    &&& tables_wf(sa.paths.paths, sb.paths.paths)
    &&& crate::recs::addrs_grew(m, m2)
}

proof fn lemma_did_pack(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        conn_fed(sa, sb, path, len),
        tables_wf(sa.paths.paths, sb.paths.paths),
        crate::recs::addrs_grew(m, m2),
    ensures
        unit_did(sa, sb, path, len, m, m2),
{
    reveal(unit_did);
}

proof fn lemma_did_addr(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, p: PathId)
    requires
        unit_did(sa, sb, path, len, m, m2),
        same_keys(sa.paths.paths, m),
        sa.paths.paths.has(p),
    ensures
        m2.contains_key(p),
        m2[p] == m[p],
{
    reveal(unit_did);
    reveal(same_keys);
    assert(m.contains_key(p));
}

/// The path `p` of `sa` alone had sent `d` lately, and the `k`th packet, new in `sb`, answers it.
#[verifier::opaque]
pub open spec fn answer_in(sa: SpecConn, sb: SpecConn, p: PathId, d: [u8; 8], k: int) -> bool {
    &&& sa.paths.paths.has(p)
    &&& recent(sa.paths.paths.path(p), d)
    &&& forall|r: PathId| r != p && #[trigger] sa.paths.paths.has(r) ==> !recent(sa.paths.paths.path(r), d)
    &&& sa.rx_log.len() <= k < sb.rx_log.len()
    &&& sb.rx_log[k].p.frames.contains(SpecFrame::PathResponse(d@))
}

/// What the run says of a unit that took an answer: the acts `x` before it and `y` after it, the connection `sa` before it and `sb`
/// after it, and the slot's addresses `m`.
#[verifier::opaque]
pub open spec fn answer_unit(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, sa: SpecConn, sb: SpecConn, m: Map<PathId, Addr>) -> bool {
    &&& x.is_prefix_of(y)
    &&& no_drop(y)
    &&& no_drop(x)
    &&& heard_alone(x, y, sa)
    &&& plains(x) == rx_pkts(sa)
    &&& plains(y) == rx_pkts(sb)
    &&& crate::counted::takes_counted(h, x, sa.paths.paths, m)
    &&& crate::slot_paths::addrs_apart(m)
    &&& same_keys(sa.paths.paths, m)
}

proof fn lemma_answer_pack(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, sa: SpecConn, sb: SpecConn, m: Map<PathId, Addr>)
    requires
        x.is_prefix_of(y),
        no_drop(y),
        no_drop(x),
        heard_alone(x, y, sa),
        plains(x) == rx_pkts(sa),
        plains(y) == rx_pkts(sb),
        crate::counted::takes_counted(h, x, sa.paths.paths, m),
        crate::slot_paths::addrs_apart(m),
        same_keys(sa.paths.paths, m),
    ensures
        answer_unit(h, x, y, sa, sb, m),
{
    reveal(answer_unit);
}

#[verifier::spinoff_prover]
proof fn lemma_answer_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
    ensures
        answer_unit(h, acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1), run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn,
            run[i].slots[c].addrs),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    assert(run[i].slots[c].q.h3s.conn.paths.paths.wf()) by {
        reveal(tables_wf);
    }
    lemma_unit_heard(h, cfg, run, units, i, c);
    lemma_unit_plains(h, cfg, run, units, i, c);
    lemma_unit_keys(h, cfg, run, units, i, c);
    lemma_unit_counts(h, cfg, run, units, i, c);
    lemma_answer_pack(h, acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1), run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn,
        run[i].slots[c].addrs);
}

/// The answer the connection logged as its `k`th packet is brought by an act past `x`, and counts for the path's address.
#[verifier::spinoff_prover]
proof fn lemma_answer_acts(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, sa: SpecConn, sb: SpecConn, m: Map<PathId, Addr>, p: PathId, k: int, d: [u8; 8])
        -> (z: int)
    requires
        answer_unit(h, x, y, sa, sb, m),
        answer_in(sa, sb, p, d, k),
    ensures
        m.contains_key(p),
        x.len() <= z,
        counted_here(h, y, z, m[p], d@),
{
    reveal(answer_in);
    reveal(answer_unit);
    reveal(same_keys);
    assert(plains(x).len() == sa.rx_log.len());
    assert(plains(y)[k] == sb.rx_log[k].p);
    let z = lemma_plain_act(x, y, k);
    assert(answered_by(y[z], d@));
    lemma_counted_before(h, x, sa.paths.paths, m, p, d);
    lemma_counted_after(h, x, y, sa, z, m[p], d@);
    z
}

/// An answer that the history of path `p` takes in unit `i`, which is no transmit, is one that an act of the unit brought and the
/// acts count for the path's address.
#[verifier::spinoff_prover]
pub proof fn lemma_history_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, n: int,
    d: [u8; 8]) -> (z: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        tr(run[i].slots[c].q.h3s.conn.paths.paths, p).len() <= n < tr(run[i + 1].slots[c].q.h3s.conn.paths.paths, p).len(),
        tr(run[i + 1].slots[c].q.h3s.conn.paths.paths, p)[n] == AmpEv::Answered(d),
    ensures
        run[i + 1].slots[c].addrs.contains_key(p),
        acts_of(run, units, i, c, i).len() <= z,
        counted_here(h, acts_of(run, units, i, c, i + 1), z, run[i + 1].slots[c].addrs[p], d@),
{
    let (s, s2) = (run[i].slots[c], run[i + 1].slots[c]);
    let (sa, sb) = (s.q.h3s.conn, s2.q.h3s.conn);
    let (path, len) = lemma_wf_of(h, cfg, run, units, i, c, p, n);
    let k = lemma_answer_fed(sa, sb, path, len, s.addrs, s2.addrs, p, n, d);
    assert(tables_wf(sa.paths.paths, sb.paths.paths)) by {
        reveal(unit_did);
    }
    lemma_answer_unit(h, cfg, run, units, i, c);
    let z = lemma_answer_acts(h, acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1), sa, sb, s.addrs, p, k, d);
    assert(same_keys(sa.paths.paths, s.addrs) && sa.paths.paths.has(p)) by {
        reveal(answer_unit);
        reveal(answer_in);
    }
    lemma_did_addr(sa, sb, path, len, s.addrs, s2.addrs, p);
    z
}

/// `answer_counts`, of the acts before the unit.
proof fn lemma_counted_before(h: Seq<Ev>, x: Seq<Act>, pa: Paths, m: Map<PathId, Addr>, p: PathId, d: [u8; 8])
    requires
        no_drop(x),
        crate::counted::takes_counted(h, x, pa, m),
        same_keys(pa, m),
        pa.has(p),
        recent(pa.path(p), d),
        forall|r: PathId| r != p && #[trigger] pa.has(r) ==> !recent(pa.path(r), d),
        crate::slot_paths::addrs_apart(m),
    ensures
        answer_counts(h, x, m[p], d@, false),
{
    reveal(same_keys);
    assert(crate::counted::claims_told(h, x, pa, m)) by {
        reveal(crate::counted::takes_counted);
    }
    assert(m.contains_key(p));
    assert(counted_at(h, x, m[p], d@, false));
    assert(!counted_elsewhere(h, x, m[p], d@)) by {
        reveal(counted_elsewhere);
        if counted_elsewhere(h, x, m[p], d@) {
            let y = choose|y: Addr| y != m[p] && #[trigger] counted_at(h, since_drop(h, x, y), y, d@, false);
            lemma_since_all(h, x, y);
            let r = choose|r: PathId| #[trigger] m.contains_key(r) && m[r] == y && pa.has(r) && recent(pa.path(r), d);
            assert(r != p);
        }
    }
}

/// ... and as they stand at the act that brought it, past those.
proof fn lemma_counted_after(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, sa: SpecConn, z: int, to: Addr, d: Seq<u8>)
    requires
        x.is_prefix_of(y),
        no_drop(y),
        heard_alone(x, y, sa),
        x.len() <= z < y.len(),
        y[z] is Opened,
        answered_by(y[z], d),
        answer_counts(h, x, to, d, false),
    ensures
        counted_here(h, y, z, to, d),
{
    let c = y.take(z);
    assert(x.is_prefix_of(c)) by {
        assert(c.take(x.len() as int) =~= y.take(x.len() as int));
    }
    assert(no_drop(c)) by {
        assert forall|k: int| 0 <= k < c.len() implies !((#[trigger] c[k]) is Dropped) by {
            assert(c[k] == y[k]);
        }
    }
    assert(no_drop(x)) by {
        assert forall|k: int| 0 <= k < x.len() implies !((#[trigger] x[k]) is Dropped) by {
            assert(y.take(x.len() as int)[k] == y[k]);
        }
    }
    assert forall|k: int| x.len() <= k < c.len() implies !((#[trigger] c[k]) is Sent) by {
        reveal(heard_alone);
        assert(c[k] == y[k]);
    }
    lemma_counts_same(h, x, c, to, d);
}

/// What a unit that is no transmit does to the connection.
proof fn lemma_fed_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (r: (Option<PathId>, nat))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
    ensures
        conn_fed(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, r.0, r.1),
        crate::recs::addrs_grew(run[i].slots[c].addrs, run[i + 1].slots[c].addrs),
{
    reveal(open_slot);
    lemma_unit_fed(h, cfg, run, units, i, c)
}

/// Both tables are well formed: a unit that took an answer logged a packet.
#[verifier::spinoff_prover]
proof fn lemma_wf_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, n: int)
    -> (r: (Option<PathId>, nat))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tr(run[i].slots[c].q.h3s.conn.paths.paths, p).len() <= n < tr(run[i + 1].slots[c].q.h3s.conn.paths.paths, p).len(),
        tr(run[i + 1].slots[c].q.h3s.conn.paths.paths, p)[n] is Answered,
    ensures
        unit_did(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, r.0, r.1, run[i].slots[c].addrs, run[i + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (sa, sb) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    let (path, len) = lemma_fed_of(h, cfg, run, units, i, c);
    assert(sb.rx_log != sa.rx_log) by {
        reveal(conn_fed);
        let (t, u) = (tr(sa.paths.paths, p), tr(sb.paths.paths, p));
        assert(quic::api_spec::conn_fed::backed(sb.rx_log.skip(sa.rx_log.len() as int), p, u[n]));
    }
    lemma_new_from(h, cfg, run, units, i, c);
    crate::paths_valid::lemma_step_fed(h, cfg, run, units, i, c);
    assert(sb.paths.paths.wf()) by {
        reveal(quic::api_spec::conn_fed::trs_lawful);
    }
    lemma_unit_heard(h, cfg, run, units, i, c);
    let (x, y) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    lemma_unit_plains(h, cfg, run, units, i, c);
    assert(sa.rx_log.len() < sb.rx_log.len()) by {
        reveal(conn_fed);
        if sa.rx_log.len() == sb.rx_log.len() {
            assert(sb.rx_log.take(sa.rx_log.len() as int) =~= sb.rx_log);
        }
    }
    let z = lemma_plain_act(x, y, sa.rx_log.len() as int);
    assert(sa.paths.paths.wf()) by {
        reveal(heard_alone);
    }
    reveal(tables_wf);
    lemma_did_pack(sa, sb, path, len, run[i].slots[c].addrs, run[i + 1].slots[c].addrs);
    (path, len)
}

/// The unit's acts go on, forget no path, and send nothing where they open a packet.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        acts_of(run, units, i, c, i).is_prefix_of(acts_of(run, units, i, c, i + 1)),
        no_drop(acts_of(run, units, i, c, i + 1)),
        no_drop(acts_of(run, units, i, c, i)),
        heard_alone(acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1), run[i].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    lemma_new_from(h, cfg, run, units, i, c);
    crate::paths_agree::lemma_view_no_drop(h, cfg, run, units, i + 1, c);
    reveal(acts_of);
    let (x, y) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    assert(no_drop(x)) by {
        assert forall|k: int| 0 <= k < x.len() implies !((#[trigger] x[k]) is Dropped) by {
            assert(y.take(x.len() as int)[k] == y[k]);
        }
    }
}

/// The connection's table and the addresses of its slot are of the same paths.
#[verifier::spinoff_prover]
proof fn lemma_unit_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
    ensures
        crate::slot_paths::addrs_apart(run[i].slots[c].addrs),
        same_keys(run[i].slots[c].q.h3s.conn.paths.paths, run[i].slots[c].addrs),
{
    hide(server_ok_run);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    crate::paths_agree::lemma_view_keys(h, cfg, run, units, i, c);
    reveal(same_keys);
}

/// What the table before the unit says of the answers that count.
#[verifier::spinoff_prover]
proof fn lemma_unit_counts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.paths.paths.wf(),
    ensures
        crate::counted::takes_counted(h, acts_of(run, units, i, c, i), run[i].slots[c].q.h3s.conn.paths.paths, run[i].slots[c].addrs),
{
    hide(server_ok_run);
    lemma_unit_keys(h, cfg, run, units, i, c);
    reveal(same_keys);
    crate::paths_agree::lemma_view_counts(h, cfg, run, units, i, c);
    reveal(acts_of);
}

} // verus!
