//! `until_moved::before_moved`, the clause of `recovery_proved` for a client that changes its address (RFC 9002 §6, §7): `life_ok` asks no less, so
//! it adds nothing to the master theorem, and it refuses what a server did wrong before the client moved, though the client did.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::act_ok::act_fine;
#[cfg(verus_keep_ghost)]
use crate::fits_run::all_fits;
#[cfg(verus_keep_ghost)]
use crate::home::*;
#[cfg(verus_keep_ghost)]
use crate::home_end::all_right;
#[cfg(verus_keep_ghost)]
use crate::home_fits::*;
#[cfg(verus_keep_ghost)]
use crate::home_full::grows_upto;
#[cfg(verus_keep_ghost)]
use crate::home_room::probes_upto;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::until_moved::*;

verus! {

/// The clause asks nothing `life_ok` does not.
#[verifier::spinoff_prover]
pub proof fn lemma_life_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        before_moved(h, cfg, l),
{
    hide(life_ok);
    crate::critic::decided::lemma_life_right(h, cfg, l);
    crate::critic::decided::lemma_life_used(h, cfg, l);
    crate::critic::decided::lemma_life_let(h, cfg, l);
    crate::critic::fits::lemma_each_fine(h, cfg, l);
    reveal(before_moved);
    assert forall|x: Addr, m: int| #[trigger] home_until(h, l, x, m) implies young_had(h, cfg, l, x, l.acts.take(m)) by {
        lemma_one_moved(h, cfg, l, x, m);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_one_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, m: int)
    requires
        all_right(h, cfg, l, l.acts),
        probes_let(h, cfg, l),
        grows_met(h, cfg, l),
        forall|n: int| 0 <= n < l.acts.len() ==> #[trigger] act_fine(h, cfg, l, n),
        home_until(h, l, x, m),
    ensures
        young_had(h, cfg, l, x, l.acts.take(m)),
{
    let f = l.acts.take(m);
    assert forall|i: int| 0 <= i < m implies #[trigger] f.take(i) == l.acts.take(i) && f[i] == l.acts[i] by {
        assert(f.take(i) =~= l.acts.take(i));
    }
    assert(all_right(h, cfg, l, f)) by {
        lemma_right_cut(h, cfg, l, l.acts, m);
    }
    assert(probes_upto(h, cfg, l, f)) by {
        reveal(probes_let);
        reveal(probes_upto);
        assert forall|i: int| 0 <= i < f.len() && (#[trigger] f[i]) is Pto implies probe_let(h, cfg, l, f.take(i)) by {
            assert(f.take(i) == l.acts.take(i) && l.acts[i] is Pto);
        }
    }
    assert(grows_upto(h, cfg, l, f)) by {
        reveal(grows_met);
        reveal(grows_upto);
        assert forall|i: int| 0 <= i < f.len() implies ((#[trigger] f[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(f.take(i), k, pn) && window_met(h, cfg, l, f.take(i), k, pn)) by {
            assert(f.take(i) == l.acts.take(i) && l.acts[i] == f[i]);
        }
    }
    assert(all_fits(h, cfg, l, x, f)) by {
        reveal(all_fits);
        assert forall|i: int| 0 <= i < f.len() implies act_fits(h, cfg, l, x, f.take(i), #[trigger] f[i]) by {
            assert(f.take(i) == l.acts.take(i) && f[i] == l.acts[i]);
            assert(f.take(i).is_prefix_of(f));
            lemma_home_take(h, f.take(i), f, x);
            assert(act_fine(h, cfg, l, i));
            crate::critic::fits::lemma_home_fits(h, cfg, l, x, i);
        }
    }
    reveal(young_had);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// A datagram that went past the window before the client moved is refused, whatever the client did later.
#[verifier::spinoff_prover]
pub proof fn lemma_early_window_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, n: int, m: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= n < m,
        home_until(h, ls[j], x, m),
        ls[j].acts[n] matches Act::Sent { at, ps, .. } && weighs_any(h, at as int, ps) && flight_bytes(h, cfg, ls[j], ls[j].acts.take(n), x) + ps_flight(ps)
            > cc(h, ls[j].acts.take(n), x).cwnd,
        probes(h, ls[j].acts.take(n)) == 0,
    ensures
        !recovery_proved(h, cfg, ls),
{
    let f = ls[j].acts.take(m);
    if before_moved(h, cfg, ls[j]) {
        assert(young_had(h, cfg, ls[j], x, f)) by {
            reveal(before_moved);
        }
        reveal(young_had);
        reveal(all_fits);
        reveal(act_fits);
        assert(f.take(n) =~= ls[j].acts.take(n));
        assert(act_fits(h, cfg, ls[j], x, f.take(n), f[n]));
    }
}

/// A clock read before the client moved, the acts that the last packet decided not all done, is refused.
pub proof fn lemma_early_tick_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, n: int, m: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= n < m,
        home_until(h, ls[j], x, m),
        ls[j].acts[n] is Tick,
        !settled(h, cfg, ls[j], ls[j].acts.take(n)) && !ending(h, cfg, ls[j], ls[j].acts.take(n)),
        !quits(ls[j].acts.take(m), n),
    ensures
        !recovery_proved(h, cfg, ls),
{
    if before_moved(h, cfg, ls[j]) {
        lemma_early_turn(h, cfg, ls[j], n, m, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_early_turn(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, m: int, x: Addr)
    requires
        before_moved(h, cfg, l),
        0 <= n < m,
        home_until(h, l, x, m),
        l.acts[n] is Tick,
        !quits(l.acts.take(m), n),
    ensures
        settled(h, cfg, l, l.acts.take(n)) || ending(h, cfg, l, l.acts.take(n)),
{
    let f = l.acts.take(m);
    assert(all_right(h, cfg, l, f)) by {
        reveal(before_moved);
        reveal(young_had);
    }
    assert(f.take(n) =~= l.acts.take(n));
    assert(f[n] == l.acts[n]);
    assert(ruled_right(h, cfg, l, f, n)) by {
        reveal(all_right);
    }
}

} // verus!
