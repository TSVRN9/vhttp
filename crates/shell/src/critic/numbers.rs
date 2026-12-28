//! `master::numbers_rise` is what `packet_allowed` asks of each packet, read over the whole life: a life that is `life_ok` has it, so it
//! adds nothing to the master theorem and only names what is proved of it (docs/areas/cl-lift.md). And a number used twice is refused, and a space
//! that does not start at 0.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;

verus! {

/// What `packet_allowed` says of packet `j`'s number.
proof fn lemma_number_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
    ensures
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == ps[j].kind ==> pkts(h, a)[i].pn < ps[j].pn,
        none_of(pkts(h, a), ps[j].kind) ==> ps[j].pn == 0,
        forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != ps[j].kind,
{
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j));
}

proof fn lemma_numbers_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n <= l.acts.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]),
    ensures
        forall|i: int, j: int| 0 <= i < j < pkts(h, l.acts.take(n)).len() && (#[trigger] pkts(h, l.acts.take(n))[i]).k == (
        #[trigger] pkts(h, l.acts.take(n))[j]).k ==> pkts(h, l.acts.take(n))[i].pn < pkts(h, l.acts.take(n))[j].pn,
        firsts_zero(pkts(h, l.acts.take(n))),
    decreases n,
{
    hide(act_ok);
    reveal(firsts_zero);
    if n > 0 {
        lemma_numbers_upto(h, cfg, l, n - 1);
        let (a, b) = (l.acts.take(n - 1), l.acts.take(n));
        assert(b.drop_last() =~= a);
        let (s, t) = (pkts(h, a), pkts(h, b));
        if let Act::Sent { at, ps, gens } = l.acts[n - 1] {
            assert forall|i: int, j: int| 0 <= i < j < t.len() && (#[trigger] t[i]).k == (#[trigger] t[j]).k implies t[i].pn < t[j].pn by {
                if j < s.len() {
                    assert(t[i] == s[i] && t[j] == s[j]);
                } else {
                    let m = j - s.len();
                    assert(act_ok(h, cfg, l, l.acts.take(n - 1), l.acts[n - 1]));
                    lemma_number_new(h, cfg, l, a, at, ps, gens, m);
                    assert(t[j] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[m]));
                    if i < s.len() {
                        assert(t[i] == s[i]);
                    } else {
                        assert(t[i] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i - s.len()]));
                    }
                }
            }
            assert forall|j: int| 0 <= j < t.len() && none_of(t.take(j), (#[trigger] t[j]).k) implies t[j].pn == 0 by {
                if j < s.len() {
                    assert(t[j] == s[j] && t.take(j) =~= s.take(j));
                } else {
                    let m = j - s.len();
                    assert(act_ok(h, cfg, l, l.acts.take(n - 1), l.acts[n - 1]));
                    lemma_number_new(h, cfg, l, a, at, ps, gens, m);
                    assert(t[j] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[m]));
                    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).k != t[j].k by {
                        assert(t.take(j)[i] == s[i]);
                    }
                }
            }
        } else {
            assert(t =~= s);
        }
    }
}

/// A life that is `life_ok` has rising numbers.
pub proof fn lemma_life_numbers(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        numbers_rise(h, l),
{
    hide(act_ok);
    lemma_numbers_upto(h, cfg, l, l.acts.len() as int);
    assert(l.acts.take(l.acts.len() as int) =~= l.acts);
}

/// A life that sent two packets of a kind with one number is refused.
pub proof fn lemma_number_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < m < pkts(h, ls[j].acts).len(),
        pkts(h, ls[j].acts)[i].k == pkts(h, ls[j].acts)[m].k,
        pkts(h, ls[j].acts)[i].pn == pkts(h, ls[j].acts)[m].pn,
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!numbers_rise(h, ls[j]));
}

/// `packet_allowed` refuses a first packet of its space with another number than 0, whatever else it has.
pub proof fn lemma_first_past_zero_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        none_of(pkts(h, a), ps[j].kind),
        ps[j].pn != 0,
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// So does what is proved of the server: a life whose first packet of a space has the number 7, say, is refused.
pub proof fn lemma_space_past_zero_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < pkts(h, ls[j].acts).len(),
        none_of(pkts(h, ls[j].acts).take(i), pkts(h, ls[j].acts)[i].k),
        pkts(h, ls[j].acts)[i].pn != 0,
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(firsts_zero);
    assert(!numbers_rise(h, ls[j]));
}

} // verus!
