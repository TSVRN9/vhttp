//! What `master::gone_known` refuses (E5, RFC 9000 §10): the state of a connection that is alive dropped in silence. And two histories it
//! takes: the connection that was idle too long, and the one that had closed.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use vstd::prelude::*;

use crate::critic::get::calm::*;
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::lost::waited;
use crate::critic::get::run::*;
use crate::master::*;
use crate::theorem::*;

verus! {

/// After the acts `a`, the last of them an open connection's, none of the grounds: nobody closed it, its time is not up, its client is
/// where it was and has shown that it is there, and it has packet numbers and connection IDs left.
pub open spec fn well_alive(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& a.len() > 0 && live_act(a.last()) && !times_up(h, cfg, l, a)
    &&& closed_by_us(h, a) is None && last_close(frames_in(h, a)) is None
    &&& !token_came(h, a, at) && !told_retire(h, a) && !asked_path(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
    &&& !unproved(a) && !moved_about(h, l)
}

/// Such a connection was dropped: the server cannot say why.
pub proof fn lemma_dropped_alive_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int)
    requires
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        well_alive(h, cfg, ls[j], ls[j].acts.drop_last(), at),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (l, a) = (ls[j], ls[j].acts.drop_last());
    assert(!gone_known(h, cfg, l)) by {
        reveal(gone_for);
        reveal(gone_else);
        assert forall|n: int| !#[trigger] timed_out_at(h, cfg, l, a, n) by {
            if timed_out_at(h, cfg, l, a, n) {
                if n < a.len() {
                    assert(live_act(a[a.len() - 1]));
                    assert(works_on(a, n));
                }
                assert(a.take(n) =~= a);
            }
        }
    }
}

/// The good run whose client falls silent: dropped once it had been idle.
#[verifier::spinoff_prover]
pub proof fn lemma_good_gone(r: Run)
    requires
        good_run(r),
        waited(r),
    ensures
        gone_known(hist(r), r.cfg, life(r)),
        gone_waited(hist(r), r.cfg, life(r)),
{
    let (h, l) = (hist(r), life(r));
    lemma_event(r);
    if r.idle {
        let a = upto(r, 16);
        crate::critic::get::idle::lemma_idle_over(r);
        assert(l.acts.drop_last() =~= a);
        lemma_when(r, 16);
        crate::critic::get::lost::lemma_first_pto(r);
        lemma_idle_up(h, r.cfg, l, a);
    }
}

/// Of a connection to one address the server may not say less than the whole idle timeout, three probe timeouts with their backoff at least:
/// dropped earlier, with no other ground, the history is refused.
pub proof fn lemma_dropped_early_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, x: Addr)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0,
        ls[j].acts.last() == (Act::Gone { at }),
        !gone_else(h, ls[j].acts.drop_last(), at),
        forall|n: int| !#[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!gone_waited(h, cfg, ls[j]));
}

/// `gone_ok`'s idle ground is one of `times_up`, and with no PTO expired of `waited_at`.
pub proof fn lemma_idle_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        idle_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a),
    ensures
        forall|at: int| #[trigger] gone_for(h, cfg, l, a, at),
        pto_count(h, cfg, l, a) == 0 ==> waited_at(h, cfg, l, a, a.len() as int),
{
    reveal(gone_for);
    assert(a.take(a.len() as int) =~= a);
    assert(timed_out_at(h, cfg, l, a, a.len() as int));
    vstd::arithmetic::power2::lemma2_to64();
}

/// The connection sent its CONNECTION_CLOSE in act `n`.
pub proof fn lemma_closed_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n < l.acts.len() - 1,
        l.acts[n] matches Act::Sent { ps, .. } && last_close(frames_of(0, arbitrary(), ps)) is Some,
    ensures
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
{
    reveal(gone_for);
    reveal(gone_else);
    let a = l.acts.drop_last();
    assert(closed_by_us(h, a.take(n + 1)) is Some) by {
        assert(a.take(n + 1).last() == l.acts[n]);
    }
    lemma_closed_stays(h, a, n + 1);
}

proof fn lemma_closed_stays(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        closed_by_us(h, a.take(n)) is Some,
    ensures
        closed_by_us(h, a) is Some,
    decreases a.len() - n,
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        assert(a.take(n + 1).drop_last() =~= a.take(n));
        lemma_closed_stays(h, a, n + 1);
    }
}

} // verus!
