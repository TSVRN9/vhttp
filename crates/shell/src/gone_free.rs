//! A connection that decided to close and at a clock read holds the CONNECTION_CLOSE back (`uses_held::close_held`): with a reason that the server
//! must or may close for, it has to end or has `lapsed` by its acts (`master::ending`, `master::lapsed`), so nothing but its close and its wake is
//! due of it (RFC 9000 §8.1, §10.2). Of a reason that only an RFC's SHOULD gives `lapsed` says nothing (`may_close`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::moves::*;
use crate::slept::lemma_open_then;
use crate::theorem::*;
use crate::turn_lives::leads;
use crate::uses_held::{close_held, lemma_held_unanswered};
use crate::uses_rest::done_for;
use crate::woven::*;
use crate::wrote::*;
use crate::exact::led_of;
use quic::route::ConnId;

verus! {

/// A reason to close that the server must or may act on.
pub open spec fn reason_shut(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    must_close(g, cfg, l, a) || exists|app: bool, c: u64| #[trigger] may_close(g, cfg, l, a, app, c)
}

/// The close of `q` is held back at the clock read `h[n]`, and it closes for such a reason.
pub open spec fn free_held(q: quictls::api_spec::qs_view::SpecQuicServer, h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    close_held(q, h, cfg, l, n) && reason_shut(h.take(n), cfg, l, until_tick(l, n)->0)
}

/// Its life has to end, or has lapsed.
#[verifier::spinoff_prover]
pub proof fn lemma_free_held_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        free_held(t.r.views[k].slots[c].q, h, cfg, ms[j], pos(t.r, k)),
    ensures
        done_for(h, cfg, ms[j], pos(t.r, k)),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let z = ms[j];
    let a = until_tick(z, n)->0;
    let g = h.take(n);
    if !must_close(g, cfg, z, a) {
        lemma_held_unanswered(t, h, cfg, ls, ms, j, c, k);
        lemma_nothing_since(t, h, cfg, ls, ms, j, c, k);
        reveal(lapsed);
        assert(lapsed(g, cfg, z, a));
    }
}

/// A connection that is not open at a clock read does nothing live after.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nothing_since(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        !(t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        !works_on(ms[j].acts, until_tick(ms[j], pos(t.r, k))->0.len() as int),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    crate::uses_held::lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    crate::gone_told::lemma_who_back(h, cfg, run, units, i, i, c);
    crate::wrote::lemma_led_heard(h, cfg, run, units, i);
    let w = led_of(run, units, i).0;
    assert(crate::slept::shut_at(run[i], w, j)) by {
        assert forall|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == j implies !(run[i].slots[d].q.h3s.conn.v_phase_spec() is Open) by {
            assert(d == c) by {
                reveal(world_ok);
            }
        }
    }
    if works_on(ms[j].acts, until_tick(ms[j], n)->0.len() as int) {
        assert(ms[j].acts == whole_of(run, units, units.len() as int)[j]);
        lemma_open_then(h, cfg, run, units, i, j);
    }
}

} // verus!
