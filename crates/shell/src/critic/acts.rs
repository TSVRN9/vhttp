//! What limits each act of a `Life` (docs/areas, mastercheck): the acts no clause limits.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// An act that opens and sends nothing and gives TLS nothing.
pub open spec fn quiet(x: Act) -> bool {
    x is Tick || x is Refused
}

proof fn lemma_quiet_sent(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        quiet(x),
    ensures
        frames_out(h, a.push(x)) == frames_out(h, a),
{
    assert(a.push(x).drop_last() =~= a);
    assert(frames_out(h, a.push(x)) =~= frames_out(h, a));
}

proof fn lemma_quiet_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        quiet(x),
    ensures
        tls(h, cfg, l, a.push(x)) == tls(h, cfg, l, a),
{
    assert(a.push(x).drop_last() =~= a);
}

proof fn lemma_quiet_ours(h: Seq<Ev>, l: Life, a: Seq<Act>, x: Act, cid: Seq<u8>)
    requires
        quiet(x),
    ensures
        ours(h, l, a.push(x), cid) == ours(h, l, a, cid),
{
    let b = a.push(x);
    lemma_quiet_sent(h, a, x);
    assert(b.take(a.len() as int) =~= a);
    if ours(h, l, a, cid) {
        lemma_ours_in(h, l, a, b, cid);
    }
    if ours(h, l, b, cid) {
        lemma_ours_in(h, l, b, a, cid);
    }
}

/// Every datagram sent by `a` is one sent by `b`.
proof fn lemma_ours_in(h: Seq<Ev>, l: Life, a: Seq<Act>, b: Seq<Act>, cid: Seq<u8>)
    requires
        frames_out(h, a) == frames_out(h, b),
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent ==> i < b.len() && b[i] == a[i],
        ours(h, l, a, cid),
    ensures
        ours(h, l, b, cid),
{
    if exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]] 0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len()
        && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == cid {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]] 0 <= i < a.len() && a[i] is Sent && 0 <= j
            < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == cid;
        assert(b[i]->Sent_ps[j].scid == cid);
    }
}

proof fn lemma_quiet_unprotected(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    lg: Option<u64>)
    requires
        quiet(x),
    ensures
        unprotected(h, cfg, l, a.push(x), d, off, k, g, lg) == unprotected(h, cfg, l, a, d, off, k, g, lg),
{
    lemma_quiet_tls(h, cfg, l, a, x);
    let f = |z: Seq<Act>| Seq::new(3, |i: int| if i == quic::conn::space_idx(k) { keys_of(h, cfg, l, z, k, g) } else { None });
    assert(f(a) =~= f(a.push(x)));
}

/// No packet of a newer key generation than `gen` has a smaller number than `pn`.
pub open spec fn in_order(a: Seq<Act>, gen: nat, pn: u64) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen: n, p: q, .. } ==> q.kind is OneRtt && n > gen ==> pn < q.pn)
}

proof fn lemma_quiet_opened(a: Seq<Act>, x: Act, k: PacketKind, gen: nat, pn: u64)
    requires
        quiet(x),
    ensures
        was_opened(a.push(x), k, pn) == was_opened(a, k, pn),
        in_order(a.push(x), gen, pn) == in_order(a, gen, pn),
{
    let b = a.push(x);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {}
    if was_opened(a, k, pn) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p: q, .. } && q.kind == k && q.pn == pn);
        assert(b[i] == a[i]);
    }
    if in_order(b, gen, pn) {
        assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { gen: n, p: q, .. } ==> q.kind is OneRtt && n > gen
            ==> pn < q.pn) by {
            assert(b[i] == a[i]);
        }
    }
}

/// `taken_ok` rests on the acts only through these.
proof fn lemma_taken_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
        seen <= b.len(),
        b.take(seen as int) == a.take(seen as int),
        forall|i: int| seen <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Opened { at: c, .. } ==> c == at),
        ours(h, l, b, p.dcid),
        !was_opened(b, p.kind, p.pn),
        p.kind is OneRtt ==> in_order(b, gen, p.pn),
        tls(h, cfg, l, b) == tls(h, cfg, l, a),
    ensures
        taken_ok(h, cfg, l, b, at, off, gen, seen, p),
{
    assert(keys_of(h, cfg, l, b, p.kind, gen) == keys_of(h, cfg, l, a, p.kind, gen));
}

proof fn lemma_quiet_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        quiet(x),
        seen <= a.len(),
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
    ensures
        taken_ok(h, cfg, l, a.push(x), at, off, gen, seen, p),
{
    let b = a.push(x);
    assert(b.take(seen as int) =~= a.take(seen as int));
    lemma_quiet_tls(h, cfg, l, a, x);
    lemma_quiet_ours(h, l, a, x, p.dcid);
    lemma_quiet_opened(a, x, p.kind, gen, p.pn);
    assert forall|i: int| seen <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: c, .. } ==> c == at) by {
        if i < a.len() {
            assert(a[i] == b[i]);
        }
    }
    lemma_taken_same(h, cfg, l, a, b, at, off, gen, seen, p);
}

proof fn lemma_quiet_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        quiet(x),
        seen <= a.len(),
        taken_ok(h, cfg, l, a.push(x), at, off, gen, seen, p),
    ensures
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
{
    let b = a.push(x);
    assert(b.take(seen as int) =~= a.take(seen as int));
    lemma_quiet_tls(h, cfg, l, a, x);
    lemma_quiet_ours(h, l, a, x, p.dcid);
    lemma_quiet_opened(a, x, p.kind, gen, p.pn);
    assert forall|i: int| seen <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { at: c, .. } ==> c == at) by {
        assert(b[i] == a[i]);
    }
    lemma_taken_same(h, cfg, l, b, a, at, off, gen, seen, p);
}

/// MM-14: a packet may be opened before it came: nothing ties `Opened`'s datagram to the turn the act stands in, so if it
/// may be opened after the clock read `h[c]` it may be opened before it. Its time is then the older one: the round trip its
/// ACK measures is shorter than any that was (RFC 9002 §5.1: latest_rtt = ack_time - send_time_of_largest_acked), and so
/// are the probe timeout, the loss delay and the idle timeout that follow.
pub proof fn lemma_opened_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        seen <= a.len(),
        opened_ok(h, cfg, l, a.push(Act::Tick { at: c }), at, off, gen, seen, p),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
        time_of(h, a.push(Act::Opened { at, off, gen, seen, p })) == time_of(h, a),
{
    let x = Act::Tick { at: c };
    assert(a.push(x).take(seen as int) =~= a.take(seen as int));
    lemma_quiet_before(h, cfg, l, a, x, at, off, gen, seen, p);
    lemma_quiet_unprotected(h, cfg, l, a, x, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind));
    assert(opened_ok(h, cfg, l, a, at, off, gen, seen, p));
    assert(a.push(Act::Opened { at, off, gen, seen, p }).drop_last() =~= a);
}

/// MM-3, what is left of it: one packet that opens to an error may be refused again and again, `Refused` using nothing up. A
/// server that must close, and neither closes nor sleeps, does something for `moves` in every turn: no clause makes it send
/// its CONNECTION_CLOSE (RFC 9000 §11.1), for `asleep_ok` is asked of a server that sleeps.
pub proof fn lemma_refused_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, code: u64)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        seen <= a.len(),
        refused_ok(h, cfg, l, a, at, off, gen, seen, code),
    ensures
        act_ok(h, cfg, l, a, Act::Refused { at, off, gen, seen, code }),
        refused_ok(h, cfg, l, a.push(Act::Refused { at, off, gen, seen, code }), at, off, gen, seen, code),
{
    let x = Act::Refused { at, off, gen, seen, code };
    let b = a.push(x);
    assert(b.take(seen as int) =~= a.take(seen as int));
    let p = choose|p: SpecPlain| #[trigger] taken_ok(h, cfg, l, a, at, off, gen, seen, p) && unprotected(
        h,
        cfg,
        l,
        a,
        ev_data(h[at]),
        off,
        p.kind,
        gen,
        largest_opened(a.take(seen as int), p.kind),
    ) == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((code, p));
    lemma_quiet_after(h, cfg, l, a, x, at, off, gen, seen, p);
    lemma_quiet_unprotected(h, cfg, l, a, x, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind));
    assert(taken_ok(h, cfg, l, b, at, off, gen, seen, p));
}

/// Both findings, for `account::lemma_account_findings`.
pub proof fn lemma_act_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: int, x: Act)
{
    if a.len() > 0 && !(a.last() is Gone) {
        match x {
            Act::Opened { at, off, gen, seen, p } => if seen <= a.len() && opened_ok(h, cfg, l, a.push(Act::Tick { at: c }), at, off, gen, seen, p) {
                lemma_opened_early(h, cfg, l, a, c, at, off, gen, seen, p);
            },
            Act::Refused { at, off, gen, seen, code } => if seen <= a.len() && refused_ok(h, cfg, l, a, at, off, gen, seen, code) {
                lemma_refused_again(h, cfg, l, a, at, off, gen, seen, code);
            },
            _ => {},
        }
    }
}

} // verus!
