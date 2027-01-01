//! `chal_live::live_at` over a unit of a run that heard the client (row mm-rec-paths, the failing timer's road step): a
//! challenge that the connection's path still holds after it is live yet.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::no_drop;
use crate::chal_live::{lemma_live_heard, live_at};
use crate::exact::led_of;
use crate::lives::*;
use crate::master::*;
use crate::roads::{heard_alone, lemma_new_from, open_slot, opened_on};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::route::ConnId;

verus! {

/// The acts of the life that connection `c` leads at view `i`, as they were at view `k`. Opaque: beside the facts about
/// them, what a run's acts unfold to does not end.
#[verifier::opaque]
pub open spec fn acts_of(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, k: int) -> Seq<Act> {
    whole_of(run, units, k)[led_of(run, units, i).0.who[c]]
}

/// The acts of `b` past `a` opened a packet, and none opened one from `x` at `t` or later.
#[verifier::opaque]
pub open spec fn heard_before(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, t: int) -> bool {
    &&& exists|k: int| a.len() <= k < b.len() && (#[trigger] b[k]) is Opened
    &&& forall|k: int| a.len() <= k < b.len() ==> !#[trigger] came_from(h, b, k, x, t)
}

/// Unit `i` opened a packet of slot `c`'s connection, none at `t` or later from `x`, and path `p` there, which is for `x`,
/// holds the challenge `d` still after it: the act that sent `d` is live yet.
#[verifier::spinoff_prover]
pub proof fn lemma_live_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, n: int,
    x: Addr, d: [u8; 8], t: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        run[i].slots[c].addrs.contains_key(p),
        run[i].slots[c].addrs[p] == x,
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        quic::path::answers(run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p), d),
        live_at(h, cfg, l, acts_of(run, units, i, c, i), n, x, d@, t),
        heard_before(h, acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1), x, t),
    ensures
        live_at(h, cfg, l, acts_of(run, units, i, c, i + 1), n, x, d@, t),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (s, s2) = (run[i].slots[c], run[i + 1].slots[c]);
    let path = lemma_unit_heard(h, cfg, run, units, i, c);
    lemma_unit_keys(h, cfg, run, units, i, c);
    lemma_unit_table(h, a, b, s.q.h3s.conn, x, t);
    lemma_unit_counts(h, cfg, run, units, i, c);
    lemma_unit_fed(h, cfg, run, units, i, c);
    lemma_live_taken(h, cfg, l, a, b, n, x, d, t, s.q.h3s.conn, s2.q.h3s.conn, s.addrs, p, path, s2.addrs);
}

/// The unit's acts go on, forget no path, and open what the connection logged.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (path: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        ({
            let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
            let (s, s2) = (run[i].slots[c], run[i + 1].slots[c]);
            &&& a.is_prefix_of(b) && no_drop(b)
            &&& opened_on(h, a, b, s.q.h3s.conn, s2.q.h3s.conn, s2.addrs, path) && heard_alone(a, b, s.q.h3s.conn)
        }),
{
    hide(server_ok_run);
    let path = lemma_new_from(h, cfg, run, units, i, c);
    crate::paths_agree::lemma_view_no_drop(h, cfg, run, units, i + 1, c);
    reveal(acts_of);
    path
}

/// The connection's table and the addresses of its slot are of the same paths.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
    ensures
        addrs_apart(run[i].slots[c].addrs),
        forall|q: PathId| #[trigger] run[i].slots[c].q.h3s.conn.paths.paths.has(q) <==> run[i].slots[c].addrs.contains_key(q),
{
    hide(server_ok_run);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    crate::paths_agree::lemma_view_keys(h, cfg, run, units, i, c);
}

/// A unit that opened a packet started from a table that is well formed.
proof fn lemma_unit_table(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, sa: SpecConn, x: Addr, t: int)
    requires
        heard_alone(a, b, sa),
        heard_before(h, a, b, x, t),
    ensures
        sa.paths.paths.wf(),
{
    reveal(heard_alone);
    reveal(heard_before);
}

/// What the table before the unit says of the answers that count.
#[verifier::spinoff_prover]
proof fn lemma_unit_counts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.paths.paths.wf(),
        forall|q: PathId| #[trigger] run[i].slots[c].q.h3s.conn.paths.paths.has(q) <==> run[i].slots[c].addrs.contains_key(q),
    ensures
        crate::counted::takes_counted(h, acts_of(run, units, i, c, i), run[i].slots[c].q.h3s.conn.paths.paths, run[i].slots[c].addrs),
{
    hide(server_ok_run);
    crate::paths_agree::lemma_view_counts(h, cfg, run, units, i, c);
    reveal(acts_of);
}

/// What the unit logged, the connection took.
#[verifier::spinoff_prover]
proof fn lemma_unit_fed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        run[i + 1].slots[c].q.h3s.conn.rx_log != run[i].slots[c].q.h3s.conn.rx_log ==> quic::api_spec::conn_fed::takes_fed(run[i].slots[c].q.h3s.conn,
            run[i + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    crate::paths_valid::lemma_step_fed(h, cfg, run, units, i, c);
}

/// The step from what the unit did.
#[verifier::spinoff_prover]
proof fn lemma_live_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, n: int, x: Addr, d: [u8; 8], t: int, sa: SpecConn,
    sb: SpecConn, m: Map<PathId, Addr>, p: PathId, path: PathId, m2: Map<PathId, Addr>)
    requires
        live_at(h, cfg, l, a, n, x, d@, t),
        a.is_prefix_of(b),
        no_drop(b),
        opened_on(h, a, b, sa, sb, m2, path),
        heard_alone(a, b, sa),
        heard_before(h, a, b, x, t),
        sb.rx_log != sa.rx_log ==> quic::api_spec::conn_fed::takes_fed(sa, sb),
        crate::counted::takes_counted(h, a, sa.paths.paths, m),
        addrs_apart(m),
        forall|q: PathId| #[trigger] sa.paths.paths.has(q) <==> m.contains_key(q),
        m.contains_key(p),
        m[p] == x,
        sb.paths.paths.has(p),
        quic::path::answers(sb.paths.paths.path(p), d),
    ensures
        live_at(h, cfg, l, b, n, x, d@, t),
{
    hide(live_at);
    hide(came_from);
    reveal(heard_before);
    lemma_heard_logged(h, a, b, sa, sb, m2, path, d);
    assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Sent) && !came_from(h, b, k, x, t) by {
        reveal(heard_alone);
    }
    lemma_live_heard(h, cfg, l, a, b, n, x, d, t, sa, sb, m, p);
}

/// What the unit opened, the connection logged: its log grew, and each answer to `d` among its acts is one the log has.
proof fn lemma_heard_logged(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, sa: SpecConn, sb: SpecConn, m: Map<PathId, Addr>, path: PathId, d: [u8; 8])
    requires
        opened_on(h, a, b, sa, sb, m, path),
        exists|k: int| a.len() <= k < b.len() && (#[trigger] b[k]) is Opened,
    ensures
        sb.rx_log != sa.rx_log,
        forall|k: int| a.len() <= k < b.len() && answered_by(#[trigger] b[k], d@) ==> quic::api_spec::conn_fed::got_resp(sa, sb, d),
{
    let k0 = choose|k: int| a.len() <= k < b.len() && (#[trigger] b[k]) is Opened;
    crate::paths_valid::lemma_opened_at(h, a, b, sa, sb, m, path, k0);
    assert forall|k: int| a.len() <= k < b.len() && answered_by(#[trigger] b[k], d@) implies quic::api_spec::conn_fed::got_resp(sa, sb, d) by {
        crate::paths_valid::lemma_opened_at(h, a, b, sa, sb, m, path, k);
        crate::paths_valid::lemma_logged_resp(sa, sb, b[k], path, d@);
    }
}

} // verus!
