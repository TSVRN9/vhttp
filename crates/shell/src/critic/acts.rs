//! What limits each act of a `Life` (docs/areas, mastercheck): when a packet may be opened or refused.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;

verus! {

/// MM-3 (fixed): one packet that opens to an error is refused again and again, so that a server that must close and does not
/// has something to do for `moves` in every turn (RFC 9000 §11.1).
pub proof fn lemma_refused_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        a.last() is Refused,
        x is Refused,
    ensures
        !act_ok(h, cfg, l, a, x),
{
    let c = a.last()->Refused_code;
    assert(a[a.len() - 1] is Refused);
    assert(broken(h, cfg, l, a, false, c));
}

proof fn lemma_tick_le(h: Seq<Ev>, at: int)
    requires
        at >= 0,
    ensures
        tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_le(h, at - 1);
    }
}

/// `held_back` keeps only what came before the turn.
proof fn lemma_not_yet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        at >= t,
    ensures
        !held_back(h, cfg, l, a, at, p),
{
}

/// MM-14 (fixed): a packet is opened before it came, or after its turn, and a round trip is measured shorter than any was (RFC
/// 9002 §5.1).
pub proof fn lemma_opened_early_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        t < tick_of(h, at),
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    if at >= 0 {
        lemma_tick_le(h, at);
        lemma_not_yet(h, cfg, l, a, t, at, p);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Received
//# packets protected with 1-RTT keys MAY be stored and later decrypted
//# and used once the handshake is complete.
/// MM-49 (fixed): such a packet, kept until the handshake completed in this turn, could not be opened then. Ours keeps one
/// datagram so (`stash_after`) and opens it in the pump that ends the handshake (`took_stash`).
pub proof fn lemma_kept_packet_lost_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        at < t,
        a.len() > 0 && !(a.last() is Gone),
        p.kind is OneRtt,
        !hs_complete(h, cfg, l, before_tick(a)),
        opened_ok(h, cfg, l, a, at, off, gen, seen, p),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

/// It may be kept no longer: once a turn began with the handshake complete, only what that turn received is opened.
pub proof fn lemma_kept_too_long_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain)
    requires
        last_tick(a) == Some(t),
        tick_of(h, at) != t,
        hs_complete(h, cfg, l, before_tick(a)),
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

/// The PTOs of the addresses packets were opened from, when none was opened.
proof fn lemma_no_longest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    requires
        n <= a.len(),
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        longest_ptos(h, cfg, l, a, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_no_longest(h, cfg, l, a, (n - 1) as nat);
        assert(!(a[n - 1] is Opened));
    }
}

/// The end of a life that a refused packet began: due at once, and over three PTOs later.
proof fn lemma_refused_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    requires
        a.len() == 1,
        a[0] is Refused,
    ensures
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a, long) == Some(time_of(h, a) + kept_for(h, cfg, l, a, long)),
{
    assert(broken(h, cfg, l, a, false, a[0]->Refused_code));
    assert(must_close(h, cfg, l, a));
    assert(end_at(h, cfg, l, a.drop_last(), long) is None);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
/// MM-48, too strict: a life begun by a refused packet has no `Opened`, so `longest_ptos` is 0 and its closing period is due as
/// it begins, while `gone_ok` keeps it for three PTOs: the server may neither sleep through them nor drop it. `y` is what it did
/// since, its CONNECTION_CLOSE say.
pub proof fn lemma_refused_birth_wakes(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, y: Act, until: Option<u64>)
    requires
        x is Refused,
        until matches Some(u) ==> time_of(h, Seq::empty().push(x)) < u,
    ensures
        ({
            let a = Seq::empty().push(x).push(y);
            &&& ending(h, cfg, l, a) ==> !asleep_ok(h, cfg, l, a, until)
            &&& end_at(h, cfg, l, a, false) == Some(time_of(h, Seq::empty().push(x)) + three_ptos(h, cfg, l, Seq::empty().push(x)))
        }),
{
    let b = Seq::<Act>::empty().push(x);
    let a = b.push(y);
    assert(a.drop_last() =~= b);
    lemma_refused_end(h, cfg, l, b, true);
    lemma_refused_end(h, cfg, l, b, false);
    lemma_no_longest(h, cfg, l, b, 1);
    let t = time_of(h, b) as int;
    assert(end_at(h, cfg, l, a, true) == Some(t));
    if ending(h, cfg, l, a) {
        assert(due_at(h, cfg, l, a, t));
    }
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_act_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Act, until: Option<u64>)
{
    if x is Refused && (until matches Some(u) ==> time_of(h, Seq::empty().push(x)) < u) {
        lemma_refused_birth_wakes(h, cfg, l, x, y, until);
    }
}

} // verus!
