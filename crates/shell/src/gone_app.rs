//! A connection whose sends show an application close of ours was closing with it from the unit that ended it on: HTTP/3 found the error in that
//! very call (RFC 9114 §8), for a connection that the call found open.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::closed_h3::{lemma_shut_since, over_from, shows_app, shut_code};
use crate::gone::*;
use crate::gone_first::{app_closing, ended_first};
use crate::gone_kept::*;
use crate::gone_stop::{lemma_recorded, lemma_still_shut};
use crate::home::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use quic::route::ConnId;

verus! {

/// Unit `m` ended connection `c` for the last packet that life `j` took, and the life sends an application close by view `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_app_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, y: Act, l: Life, code: u64)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        ended_first(h, cfg, run, units, l, m, c, j, y),
        closed_by_us(h, led_of(run, units, i).0.ls[j].acts) == Some((true, code)),
    ensures
        app_closing(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    lemma_quiet_after(h, cfg, run, units, l, m, c, j, y);
    let a = led_of(run, units, i).0.ls[j].acts;
    let q = run[i].slots[c].q;
    assert(led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j) by {
        crate::gone_told::lemma_who_back(h, cfg, run, units, m, i, c);
    }
    lemma_shut_at(h, cfg, run, units, i, c);
    lemma_recorded(h, a, q.v_conn_spec(), code);
    assert(shows_app(run, c, i, code)) by {
        let (n, k, f) = crate::close_said::lemma_first_shut(h, a);
        lemma_sent_place(a, n);
        let z = sents(a.take(n)).len() as int;
        assert(a[n]->Sent_ps[k].frames[f] is ConnectionClose);
        assert(has_close(sent_log(q)[z]));
        reveal(shows_app);
    }
    assert(over_from(run, c, m, i)) by {
        assert forall|k: int| m < k < i implies !conn_open((#[trigger] run[k]).slots[c].q) by {
            lemma_still_shut(h, cfg, run, units, m, i, k, c);
        }
        reveal(over_from);
    }
    lemma_shut_since(h, cfg, run, units, m, i, c, code);
    lemma_shut_at(h, cfg, run, units, m, c);
    lemma_shut_at(h, cfg, run, units, m + 1, c);
    lemma_mute_after(h, cfg, run, units, m, c, j);
    reveal(shows_app);
}

/// Nor had the slot's connection sent a close right after the unit: it sent none before, open, and nothing in the unit.
pub(crate) proof fn lemma_mute_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        forall|t: int| led_of(run, units, m).0.ls[j].acts.len() <= t < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !((#[trigger] led_of(run, units,
            m + 1).0.ls[j].acts[t]) is Sent),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|z: int| 0 <= z < sent_log(run[m + 1].slots[c].q).len() ==> !has_close(#[trigger] sent_log(run[m + 1].slots[c].q)[z]),
{
    hide(server_ok_run);
    lemma_shut_at(h, cfg, run, units, m, c);
    lemma_shut_at(h, cfg, run, units, m + 1, c);
    let (x, y) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
    let xs = y.skip(x.len() as int);
    assert(y =~= x + xs);
    lemma_sents_more(x, xs);
    assert forall|t: int| 0 <= t < xs.len() implies !((#[trigger] xs[t]) is Sent) by {
        assert(xs[t] == y[x.len() + t]);
    }
    lemma_sents_none(xs);
    assert(sents(x) + Seq::<Seq<quic::datagram::SpecOutPacket>>::empty() =~= sents(x));
    let (o, n) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    assert forall|z: int| 0 <= z < sent_log(n).len() implies !has_close(#[trigger] sent_log(n)[z]) by {
        lemma_open_mute(o.v_conn_spec(), sents(x), z);
    }
}

/// The unit sent nothing.
pub(crate) proof fn lemma_quiet_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act)
    requires
        ended_first(h, cfg, run, units, l, m, c, j, y),
    ensures
        ({
            let (b, d) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
            &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
            &&& forall|t: int| b.len() <= t < d.len() ==> !((#[trigger] d[t]) is Sent)
        }),
{
    hide(led_of);
    reveal(ended_first);
    let (b, d) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
    assert forall|t: int| b.len() <= t < d.len() implies !((#[trigger] d[t]) is Sent) by {
        assert(d.skip(b.len() as int)[t - b.len()] == d[t]);
    }
}

/// What the slot's connection recorded of its life's sends, at view `k`.
pub(crate) proof fn lemma_shut_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let a = w.ls[w.who[c]].acts;
            shut_by(sents(a), run[k].slots[c].q.v_conn_spec()) && sents(a) == sent_log(run[k].slots[c].q)
        }),
{
    hide(server_ok_run);
    crate::shut::lemma_shut_upto(h, cfg, run, units, k);
    reveal(lives_shut);
}

/// An open connection has sent no CONNECTION_CLOSE.
proof fn lemma_open_mute(v: quic::api_spec::conn_view::SpecConn, s: Seq<Seq<quic::datagram::SpecOutPacket>>, z: int)
    requires
        shut_by(s, v),
        v.v_phase_spec() is Open,
        0 <= z < s.len(),
    ensures
        !has_close(s[z]),
{
    reveal(shut_by);
    assert(recorded(s[z], v));
}

} // verus!
