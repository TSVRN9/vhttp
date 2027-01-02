//! RFC 9000 §8.2.2, §8.2.3, §19.17 over a datagram (req-11): what the path table took of the PATH_CHALLENGE and
//! PATH_RESPONSE frames of the packets it processed. A packet may be dropped (its DCID, `gate_packet`), so the statement
//! names the packets taken (`took`): exactly those whose numbers were recorded (§13.1). Of their frames, in order, every
//! PATH_CHALLENGE is recorded on the path the datagram came on and a response owed for each, up to `MAX_RESPONSES`; no
//! other path gains one; and a path newly validated (but the handshake's, which a Handshake packet validates, §8.1) had
//! a sent challenge that one of the PATH_RESPONSEs answers, whatever path that frame came on.
use super::*;

verus! {

/// Path `q` of `o`, a fresh one if the table has none.
pub open spec fn known_path(o: crate::path::Paths, q: PathId) -> SpecPath {
    if o.has(q) { o.path(q) } else { crate::path::fresh_path(q) }
}

pub open spec fn data_views(s: Seq<[u8; 8]>) -> Seq<Seq<u8>> {
    s.map_values(|a: [u8; 8]| a@)
}

/// The data of the PATH_CHALLENGEs of `fs`, in order.
pub open spec fn challenges_in(fs: Seq<SpecFrame>) -> Seq<Seq<u8>>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        match fs.last() {
            SpecFrame::PathChallenge(y) => challenges_in(fs.drop_last()).push(y),
            _ => challenges_in(fs.drop_last()),
        }
    }
}

/// The first `MAX_RESPONSES`: a path owes no more at a time (the peer retransmits, RFC 9000 §8.2.1).
pub open spec fn owed_cap(s: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    if s.len() <= MAX_RESPONSES { s } else { s.take(MAX_RESPONSES as int) }
}

/// A PATH_RESPONSE of `fs` carries the data of a challenge sent on `p` that it still answers for (§8.2.3, `path::takes`).
pub open spec fn answered_in(p: SpecPath, fs: Seq<SpecFrame>) -> bool {
    exists|j: int| 0 <= j < fs.len() && (#[trigger] fs[j] matches SpecFrame::PathResponse(y) && exists|d: [u8; 8]| d@ == y
        && #[trigger] crate::path::takes(p, d))
}

/// `r`'s sent challenge, if any, is `p`'s: one drawn since is owed. `r` answers for no data that `p` did not, has sent among
/// its newest what `p` had, and is validated if `p` was.
pub open spec fn chal_same(p: SpecPath, r: SpecPath) -> bool {
    &&& p.state is Validated ==> r.state is Validated
    &&& r.challenge is Some && !r.owed ==> p.challenge == r.challenge && !p.owed
    &&& forall|d: [u8; 8]| #[trigger] crate::path::takes(r, d) ==> crate::path::takes(p, d)
    &&& forall|d: [u8; 8]| #[trigger] crate::path::recent(r, d) <==> crate::path::recent(p, d)
}

/// §14.2: what was sent, and what showed that the path takes 1200 bytes, stay. Apart from `chal_same`: the facts of a
/// packet taken and of a timer need it, not those of a send.
pub open spec fn size_kept(p: SpecPath, r: SpecPath) -> bool {
    &&& r.sent == p.sent
    &&& p.mtu_ok ==> r.mtu_ok
}

/// A path `p` left alone by the PATH frames' rules: nothing recorded, nothing owed, no new sent challenge.
pub open spec fn path_idle(p: SpecPath, r: SpecPath) -> bool {
    &&& r.challenges_rcvd == p.challenges_rcvd
    &&& r.responses == p.responses
    &&& chal_same(p, r)
    &&& size_kept(p, r)
}

pub open spec fn paths_idle(o: crate::path::Paths, c: crate::path::Paths) -> bool {
    forall|q: PathId| #[trigger] c.has(q) ==> path_idle(known_path(o, q), c.path(q))
}

/// Path `p` became `r` by the frames `fs`, whose challenges `ch` came on it; `hs`: it may be validated otherwise.
pub open spec fn path_took(p: SpecPath, r: SpecPath, ch: Seq<Seq<u8>>, fs: Seq<SpecFrame>, hs: bool) -> bool {
    &&& data_views(r.challenges_rcvd) == data_views(p.challenges_rcvd) + ch
    &&& data_views(r.responses) == owed_cap(data_views(p.responses) + ch)
    &&& chal_same(p, r)
    &&& size_kept(p, r)
    &&& !hs && r.state is Validated && !(p.state is Validated) ==> answered_in(p, fs)
}

/// A challenge that is out after `fs` had no answer among them, but where another path had sent the same data.
#[verifier::opaque]
pub open spec fn out_unanswered(o: crate::path::Paths, c: crate::path::Paths, fs: Seq<SpecFrame>) -> bool {
    forall|q: PathId, d: [u8; 8]| #[trigger] c.has(q) && #[trigger] crate::path::answers(c.path(q), d) && fs.contains(SpecFrame::PathResponse(d@))
        ==> crate::path::sent_elsewhere(o, q, d)
}

/// RFC 9000 §8.2.3: a PATH_RESPONSE of `fs` whose data a path of `c` still answers for validated that path, where the
/// path was the data's sole taker (`path::sole_taker`; else the answer is told of no challenge, §8.2.1). §14.2: where
/// the data went in 1200 bytes on that path and on no other, it takes 1200 bytes, whether the challenge was still kept or
/// an answer had come before.
#[verifier::opaque]
pub open spec fn resp_landed(o: crate::path::Paths, c: crate::path::Paths, fs: Seq<SpecFrame>) -> bool {
    &&& forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] crate::path::takes(c.path(q), d) && fs.contains(SpecFrame::PathResponse(d@))
        ==> c.state_spec(q) is Validated || !crate::path::sole_taker(o, q, d)
    &&& forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] crate::path::past_wide(known_path(o, q).sent, d) && fs.contains(SpecFrame::PathResponse(d@))
        && !crate::path::sent_elsewhere(o, q, d) ==> c.path(q).mtu_ok
}

/// The sole taker of `d` stays it while its path still takes `d`, over paths that are as `chal_same` has them.
pub proof fn lemma_sole_stays(a: crate::path::Paths, b: crate::path::Paths, q: PathId, d: [u8; 8])
    requires
        forall|r: PathId| #[trigger] b.has(r) ==> chal_same(known_path(a, r), b.path(r)),
        a.has(q),
        b.has(q),
        crate::path::takes(b.path(q), d),
        crate::path::sole_taker(a, q, d),
    ensures
        crate::path::sole_taker(b, q, d),
{
    assert(chal_same(known_path(a, q), b.path(q)));
    if crate::path::sent_elsewhere(b, q, d) {
        let r = choose|r: PathId| r != q && #[trigger] b.has(r) && crate::path::recent(b.path(r), d);
        assert(chal_same(known_path(a, r), b.path(r)));
        assert(crate::path::recent(known_path(a, r), d));
        assert(a.has(r));
    }
    assert(chal_same(known_path(a, q), b.path(q)));
    assert(crate::path::recent(b.path(q), d));
}

/// The table `o` took the frames `fs`, received on `path`, and became `c`; `hs` is the handshake's path.
#[verifier::opaque]
pub open spec fn paths_took(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, fs: Seq<SpecFrame>) -> bool {
    // No frame of a packet on an unknown path is taken: its packet adds the path first.
    &&& !c.has(path) ==> fs.len() == 0
    &&& forall|q: PathId| #[trigger] c.has(q) ==> path_took(known_path(o, q), c.path(q), if q == path {
        challenges_in(fs)
    } else {
        Seq::empty()
    }, fs, q == hs)
    &&& out_unanswered(o, c, fs)
    &&& resp_landed(o, c, fs)
}

/// The frames of the packets of `ps` that `took` marks, in order.
pub open spec fn taken_frames(ps: Seq<SpecPlain>, took: Seq<bool>) -> Seq<SpecFrame>
    decreases took.len(),
{
    if took.len() == 0 {
        Seq::empty()
    } else {
        let n = took.len() - 1;
        if took[n] { taken_frames(ps, took.drop_last()) + ps[n].frames } else { taken_frames(ps, took.drop_last()) }
    }
}

/// Packet number `pn` of space `k` is one of the marked packets'.
pub open spec fn took_pn(ps: Seq<SpecPlain>, took: Seq<bool>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == k && ps[i].pn == pn
}

pub(super) proof fn lemma_challenges_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        challenges_in(a + b) == challenges_in(a) + challenges_in(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(challenges_in(a) + challenges_in(b) =~= challenges_in(a));
    } else {
        lemma_challenges_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(challenges_in(a + b) =~= challenges_in(a) + challenges_in(b));
    }
}

proof fn lemma_cap_cat(x: Seq<Seq<u8>>, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    ensures
        owed_cap(owed_cap(x + a) + b) == owed_cap(x + (a + b)),
{
    assert(owed_cap(owed_cap(x + a) + b) =~= owed_cap(x + (a + b)));
}

/// Nothing taken: a table left alone took no frame. `wf` bounds the responses owed.
pub proof fn lemma_took_idle_at(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId)
    requires
        forall|q: PathId| #[trigger] o.has(q) ==> o.path(q).responses.len() <= MAX_RESPONSES,
        paths_idle(o, c),
        forall|q: PathId| q != hs && #[trigger] c.has(q) && c.state_spec(q) is Validated ==> known_path(o, q).state is Validated,
    ensures
        paths_took(o, c, hs, path, Seq::empty()),
{
    reveal(paths_took);
    reveal(out_unanswered);
    assert(resp_landed(o, c, Seq::empty())) by {
        reveal(resp_landed);
    }
    assert(challenges_in(Seq::<SpecFrame>::empty()) =~= Seq::<Seq<u8>>::empty());
    assert forall|q: PathId| #[trigger] c.has(q) implies path_took(known_path(o, q), c.path(q), Seq::empty(), Seq::empty(), q == hs) by {
        let p = known_path(o, q);
        assert(data_views(p.challenges_rcvd) + Seq::<Seq<u8>>::empty() =~= data_views(p.challenges_rcvd));
        assert(data_views(p.responses) + Seq::<Seq<u8>>::empty() =~= data_views(p.responses));
        assert(data_views(p.responses).len() == p.responses.len());
        assert(c.state_spec(q) == c.path(q).state);
    }
}

/// `lemma_took_idle_at` from a well-formed table.
pub(super) proof fn lemma_took_idle(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId)
    requires
        o.wf(),
        paths_idle(o, c),
        forall|q: PathId| q != hs && #[trigger] c.has(q) && c.state_spec(q) is Validated ==> known_path(o, q).state is Validated,
    ensures
        paths_took(o, c, hs, path, Seq::empty()),
{
    o.lemma_wf();
    assert forall|q: PathId| #[trigger] o.has(q) implies o.path(q).responses.len() <= MAX_RESPONSES by {
        assert(crate::path::path_ok(o.path(q)));
    }
    lemma_took_idle_at(o, c, hs, path);
}

/// A PATH_CHALLENGE taken on `path`, every other path left.
pub(super) proof fn lemma_took_challenge(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, y: Seq<u8>)
    requires
        o.wf(),
        o.has(path),
        kept(o, c, path),
        challenge_taken(o.path(path), c.path(path), y),
    ensures
        paths_took(o, c, hs, path, seq![SpecFrame::PathChallenge(y)]),
{
    reveal(paths_took);
    o.lemma_wf();
    let fs = seq![SpecFrame::PathChallenge(y)];
    lemma_none_out(o, c, SpecFrame::PathChallenge(y));
    lemma_none_landed(o, c, SpecFrame::PathChallenge(y));
    assert(fs.drop_last() =~= Seq::<SpecFrame>::empty());
    assert(challenges_in(fs.drop_last()) =~= Seq::<Seq<u8>>::empty());
    assert(challenges_in(fs) =~= seq![y]);
    let a = choose|a: [u8; 8]| a@ == y && c.path(path) == (SpecPath {
        responses: if o.path(path).responses.len() < MAX_RESPONSES { o.path(path).responses.push(a) } else { o.path(path).responses },
        challenges_rcvd: #[trigger] o.path(path).challenges_rcvd.push(a),
        amp_trace: o.path(path).amp_trace.push(crate::amp::AmpEv::Challenged(a)),
        ..o.path(path)
    });
    assert forall|q: PathId| #[trigger] c.has(q) implies path_took(known_path(o, q), c.path(q), if q == path {
        challenges_in(fs)
    } else {
        Seq::empty()
    }, fs, q == hs) by {
        let p = known_path(o, q);
        assert(o.has(q));
        assert(crate::path::path_ok(o.path(q)));
        if q == path {
            assert(data_views(p.challenges_rcvd.push(a)) =~= data_views(p.challenges_rcvd) + seq![y]);
            if p.responses.len() < MAX_RESPONSES {
                assert(data_views(p.responses.push(a)) =~= data_views(p.responses) + seq![y]);
            } else {
                assert(owed_cap(data_views(p.responses) + seq![y]) =~= data_views(p.responses));
            }
        } else {
            assert(c.path(q) == o.path(q));
            assert(data_views(p.challenges_rcvd) + Seq::<Seq<u8>>::empty() =~= data_views(p.challenges_rcvd));
            assert(data_views(p.responses) + Seq::<Seq<u8>>::empty() =~= data_views(p.responses));
        }
    }
}

/// ... nor lands one.
proof fn lemma_none_landed(o: crate::path::Paths, c: crate::path::Paths, f: SpecFrame)
    requires
        !(f is PathResponse),
    ensures
        resp_landed(o, c, seq![f]),
{
    reveal(resp_landed);
    assert forall|d: [u8; 8]| !#[trigger] seq![f].contains(SpecFrame::PathResponse(d@)) by {
        assert(seq![f][0] == f);
    }
}

/// A frame that is no PATH_RESPONSE answers nothing.
proof fn lemma_none_out(o: crate::path::Paths, c: crate::path::Paths, f: SpecFrame)
    requires
        !(f is PathResponse),
    ensures
        out_unanswered(o, c, seq![f]),
{
    reveal(out_unanswered);
    assert forall|d: [u8; 8]| !#[trigger] seq![f].contains(SpecFrame::PathResponse(d@)) by {
        assert(seq![f][0] == f);
    }
}

/// A frame that is no PATH_CHALLENGE and no PATH_RESPONSE: as nothing taken.
pub proof fn lemma_took_other(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, f: SpecFrame)
    requires
        paths_took(o, c, hs, path, Seq::empty()),
        c.has(path),
        !(f is PathChallenge) && !(f is PathResponse),
    ensures
        paths_took(o, c, hs, path, seq![f]),
{
    reveal(paths_took);
    let fs = seq![f];
    lemma_none_out(o, c, f);
    lemma_none_landed(o, c, f);
    assert(fs.drop_last() =~= Seq::<SpecFrame>::empty());
    assert(fs.last() == f);
    assert(challenges_in(fs) == challenges_in(Seq::<SpecFrame>::empty()));
}

/// A PATH_RESPONSE with data `y`: only paths whose sent challenge it answers are newly validated.
pub(super) proof fn lemma_took_response(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, y: Seq<u8>)
    requires
        o.wf(),
        c.ids() == o.ids(),
        c.has(path),
        paths_idle(o, c),
        response_taken(o, c, y),
    ensures
        paths_took(o, c, hs, path, seq![SpecFrame::PathResponse(y)]),
{
    reveal(paths_took);
    o.lemma_wf();
    let fs = seq![SpecFrame::PathResponse(y)];
    assert(fs.drop_last() =~= Seq::<SpecFrame>::empty());
    assert(fs.last() == SpecFrame::PathResponse(y));
    assert(challenges_in(fs.drop_last()) =~= Seq::<Seq<u8>>::empty());
    assert(challenges_in(fs) =~= Seq::<Seq<u8>>::empty());
    let a = choose|a: [u8; 8]| a@ == y && #[trigger] response_data(o, c, a);
    assert(out_unanswered(o, c, fs)) by {
        reveal(out_unanswered);
        assert forall|q: PathId, d: [u8; 8]| #[trigger] c.has(q) && #[trigger] crate::path::answers(c.path(q), d) && fs.contains(SpecFrame::PathResponse(d@))
            implies crate::path::sent_elsewhere(o, q, d) by {
            assert(fs[0] == SpecFrame::PathResponse(d@));
            assert(d =~= a);
        }
    }
    assert(resp_landed(o, c, fs)) by {
        reveal(resp_landed);
        assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] crate::path::takes(c.path(q), d) && fs.contains(SpecFrame::PathResponse(d@))
            implies c.state_spec(q) is Validated || !crate::path::sole_taker(o, q, d) by {
            assert(fs[0] == SpecFrame::PathResponse(d@));
            assert(d =~= a);
        }
        assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] crate::path::past_wide(known_path(o, q).sent, d) && fs.contains(SpecFrame::PathResponse(d@))
            && !crate::path::sent_elsewhere(o, q, d) implies c.path(q).mtu_ok by {
            assert(fs[0] == SpecFrame::PathResponse(d@));
            assert(d =~= a);
            assert(o.has(q));
            assert(chal_same(known_path(o, q), c.path(q)));
            if !o.path(q).mtu_ok {
                assert(crate::path::path_ok(o.path(q)));
                crate::api_spec::path_run::lemma_wide_taken(o.path(q), d);
                assert(crate::path::recent(o.path(q), d));
                assert(crate::path::sole_taker(o, q, d));
            }
        }
    }
    assert forall|q: PathId| #[trigger] c.has(q) implies path_took(known_path(o, q), c.path(q), Seq::empty(), fs, q == hs) by {
        let p = known_path(o, q);
        assert(o.has(q));
        assert(crate::path::path_ok(o.path(q)));
        assert(data_views(p.challenges_rcvd) + Seq::<Seq<u8>>::empty() =~= data_views(p.challenges_rcvd));
        assert(data_views(p.responses) + Seq::<Seq<u8>>::empty() =~= data_views(p.responses));
        if c.path(q).state is Validated && !(p.state is Validated) {
            assert(o.state_spec(q) == p.state && c.state_spec(q) == c.path(q).state);
            assert(crate::path::takes(o.path(q), a));
            assert(fs[0] == SpecFrame::PathResponse(y));
        }
    }
}

/// An answer in one stretch is one in the whole; `m`, what `p` became, answers for no more than `p`.
proof fn lemma_answered_cat(p: SpecPath, m: SpecPath, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>, first: bool)
    requires
        first ==> answered_in(p, f1),
        !first ==> answered_in(m, f2) && chal_same(p, m),
    ensures
        answered_in(p, f1 + f2),
{
    let fs = f1 + f2;
    let (x, g, base) = if first { (p, f1, 0int) } else { (m, f2, f1.len() as int) };
    let j = choose|j: int| 0 <= j < g.len() && (#[trigger] g[j] matches SpecFrame::PathResponse(y) && exists|d: [u8; 8]| d@ == y
        && #[trigger] crate::path::takes(x, d));
    let y = g[j]->PathResponse_0;
    let d = choose|d: [u8; 8]| d@ == y && #[trigger] crate::path::takes(x, d);
    assert(crate::path::takes(p, d));
    assert(fs[base + j] == g[j]);
}

/// What was out before stays out only if it had no answer, stretch after stretch.
proof fn lemma_out_cat(a: crate::path::Paths, b: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>)
    requires
        paths_took(a, b, hs, path, f1),
        paths_took(b, c, hs, path, f2),
        forall|q: PathId| #[trigger] a.has(q) ==> b.has(q),
        forall|q: PathId| #[trigger] b.has(q) ==> c.has(q),
    ensures
        out_unanswered(a, c, f1 + f2),
{
    let fs = f1 + f2;
    assert forall|q: PathId, d: [u8; 8]| b.has(q) && #[trigger] crate::path::answers(b.path(q), d) implies a.has(q) && crate::path::answers(a.path(q), d) by {
        lemma_out_before(a, b, hs, path, f1, q, d);
    }
    assert forall|q: PathId, d: [u8; 8]| #[trigger] c.has(q) && #[trigger] crate::path::answers(c.path(q), d) && fs.contains(SpecFrame::PathResponse(d@))
        implies crate::path::sent_elsewhere(a, q, d) by {
        lemma_out_before(b, c, hs, path, f2, q, d);
        let j = choose|j: int| 0 <= j < fs.len() && fs[j] == SpecFrame::PathResponse(d@);
        reveal(paths_took);
        reveal(out_unanswered);
        if j < f1.len() {
            assert(f1[j] == fs[j]);
        } else {
            assert(f2[j - f1.len()] == fs[j]);
            assert(crate::path::sent_elsewhere(b, q, d));
            let r = choose|r: PathId| r != q && #[trigger] b.has(r) && crate::path::recent(b.path(r), d);
            assert(chal_same(known_path(a, r), b.path(r)));
            assert(crate::path::recent(known_path(a, r), d));
            assert(a.has(r));
        }
    }
    reveal(out_unanswered);
}

/// A challenge that is out after `fs` was out before.
pub proof fn lemma_out_before(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, fs: Seq<SpecFrame>, q: PathId, d: [u8; 8])
    requires
        paths_took(o, c, hs, path, fs),
        c.has(q),
        crate::path::answers(c.path(q), d),
    ensures
        o.has(q) && crate::path::answers(o.path(q), d),
{
    reveal(paths_took);
    assert(chal_same(known_path(o, q), c.path(q)));
}

/// What landed stays landed, stretch after stretch.
proof fn lemma_landed_cat(a: crate::path::Paths, b: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>)
    requires
        paths_took(a, b, hs, path, f1),
        paths_took(b, c, hs, path, f2),
        forall|q: PathId| #[trigger] a.has(q) ==> b.has(q),
        forall|q: PathId| #[trigger] b.has(q) ==> c.has(q),
    ensures
        resp_landed(a, c, f1 + f2),
{
    let fs = f1 + f2;
    reveal(paths_took);
    reveal(resp_landed);
    assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] crate::path::takes(c.path(q), d) && fs.contains(SpecFrame::PathResponse(d@))
        implies c.state_spec(q) is Validated || !crate::path::sole_taker(a, q, d) by {
        assert(chal_same(known_path(b, q), c.path(q)));
        assert(crate::path::takes(known_path(b, q), d));
        assert(b.has(q));
        assert(chal_same(known_path(a, q), b.path(q)));
        let j = choose|j: int| 0 <= j < fs.len() && fs[j] == SpecFrame::PathResponse(d@);
        if crate::path::sole_taker(a, q, d) && !(c.state_spec(q) is Validated) {
            assert(a.has(q));
            if j < f1.len() {
                assert(f1[j] == fs[j]);
                assert(b.state_spec(q) is Validated);
            } else {
                assert(f2[j - f1.len()] == fs[j]);
                assert forall|r: PathId| #[trigger] b.has(r) implies chal_same(known_path(a, r), b.path(r)) by {
                    assert(path_took(known_path(a, r), b.path(r), if r == path {
                        challenges_in(f1)
                    } else {
                        Seq::empty()
                    }, f1, r == hs));
                }
                lemma_sole_stays(a, b, q, d);
            }
        }
    }
    assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] crate::path::past_wide(known_path(a, q).sent, d) && fs.contains(SpecFrame::PathResponse(d@))
        && !crate::path::sent_elsewhere(a, q, d) implies c.path(q).mtu_ok by {
        assert(a.has(q));
        assert(b.has(q));
        assert forall|r: PathId| #[trigger] b.has(r) implies chal_same(known_path(a, r), b.path(r)) by {
            assert(path_took(known_path(a, r), b.path(r), if r == path {
                challenges_in(f1)
            } else {
                Seq::empty()
            }, f1, r == hs));
        }
        assert(chal_same(known_path(a, q), b.path(q)));
        assert(chal_same(known_path(b, q), c.path(q)));
        let j = choose|j: int| 0 <= j < fs.len() && fs[j] == SpecFrame::PathResponse(d@);
        if j < f1.len() {
            assert(f1[j] == fs[j]);
            assert(b.path(q).mtu_ok);
        } else {
            assert(f2[j - f1.len()] == fs[j]);
            assert(crate::path::past_wide(known_path(b, q).sent, d));
            if crate::path::sent_elsewhere(b, q, d) {
                let r = choose|r: PathId| r != q && #[trigger] b.has(r) && crate::path::recent(b.path(r), d);
                assert(chal_same(known_path(a, r), b.path(r)));
                assert(crate::path::recent(known_path(a, r), d));
                assert(a.has(r));
            }
        }
    }
}

/// What a taking of frames says of the paths, one by one, and of the PATH_RESPONSEs.
pub proof fn lemma_took_landed(o: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, fs: Seq<SpecFrame>)
    requires
        paths_took(o, c, hs, path, fs),
    ensures
        forall|q: PathId| #[trigger] c.has(q) ==> chal_same(known_path(o, q), c.path(q)),
        resp_landed(o, c, fs),
        crate::api_spec::path_heard::sizes_kept(o, c),
{
    reveal(paths_took);
    assert forall|q: PathId| o.has(q) && #[trigger] c.has(q) implies size_kept(o.path(q), c.path(q)) by {
        assert(path_took(known_path(o, q), c.path(q), if q == path {
            challenges_in(fs)
        } else {
            Seq::empty()
        }, fs, q == hs));
    }
    assert forall|q: PathId| #[trigger] c.has(q) implies chal_same(known_path(o, q), c.path(q)) by {
        assert(path_took(known_path(o, q), c.path(q), if q == path {
            challenges_in(fs)
        } else {
            Seq::empty()
        }, fs, q == hs));
    }
}

/// Frames taken one stretch after another. No path is ever removed.
pub proof fn lemma_took_cat(a: crate::path::Paths, b: crate::path::Paths, c: crate::path::Paths, hs: PathId, path: PathId, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>)
    requires
        paths_took(a, b, hs, path, f1),
        paths_took(b, c, hs, path, f2),
        forall|q: PathId| #[trigger] a.has(q) ==> b.has(q),
        forall|q: PathId| #[trigger] b.has(q) ==> c.has(q),
        forall|q: PathId| #[trigger] c.has(q) && !b.has(q) ==> !a.has(q),
    ensures
        paths_took(a, c, hs, path, f1 + f2),
{
    lemma_out_cat(a, b, c, hs, path, f1, f2);
    lemma_landed_cat(a, b, c, hs, path, f1, f2);
    reveal(paths_took);
    lemma_challenges_cat(f1, f2);
    let fs = f1 + f2;
    assert forall|q: PathId| #[trigger] c.has(q) implies path_took(known_path(a, q), c.path(q), if q == path {
        challenges_in(fs)
    } else {
        Seq::empty()
    }, fs, q == hs) by {
        let (p, m, r) = (known_path(a, q), known_path(b, q), c.path(q));
        let e = Seq::<Seq<u8>>::empty();
        let h1 = if q == path { challenges_in(f1) } else { e };
        let h2 = if q == path { challenges_in(f2) } else { e };
        let h = if q == path { challenges_in(fs) } else { e };
        assert(h =~= h1 + h2);
        if b.has(q) {
            assert(path_took(p, m, h1, f1, q == hs));
        } else {
            // Not in `b`, so not in `a`: fresh in both, and `f1` is empty if it is the datagram's.
            assert(p == m);
            assert(challenges_in(Seq::<SpecFrame>::empty()) =~= e);
            assert(h1 =~= e) by {
                if q == path {
                    assert(f1 =~= Seq::<SpecFrame>::empty());
                }
            }
            assert(h =~= h2);
        }
        assert(path_took(m, r, h2, f2, q == hs));
        if b.has(q) {
            assert((data_views(p.challenges_rcvd) + h1) + h2 =~= data_views(p.challenges_rcvd) + h);
            lemma_cap_cat(data_views(p.responses), h1, h2);
            if q != hs && r.state is Validated && !(p.state is Validated) {
                if m.state is Validated {
                    lemma_answered_cat(p, p, f1, f2, true);
                } else {
                    lemma_answered_cat(p, m, f1, f2, false);
                }
            }
        }
    }
}

/// A frame that touches no table: PADDING, PING, CONNECTION_CLOSE.
pub(super) open(super) spec fn frame_still(f: SpecFrame) -> bool {
    f is Padding || f is Ping || f is ConnectionClose
}

impl Connection {
    /// `on_frames_b`'s loop: the first `x` of its frames `fs` taken by the paths and the streams, one opaque fact.
    #[verifier::opaque]
    pub(super) open(super) spec fn frames_took(o: Connection, c: Connection, path: PathId, fs: Seq<SpecFrame>, x: int) -> bool {
        &&& paths_took(o.paths, c.paths, o.hs_path, path, fs.take(x))
        &&& streams_took(o.streams, c.streams, fs.take(x))
    }

    pub(super) proof fn lemma_frames_took_nil(o: Connection, path: PathId, fs: Seq<SpecFrame>)
        requires
            o.paths.wf(),
        ensures
            Connection::frames_took(o, o, path, fs, 0),
    {
            reveal(Connection::frames_took);
        lemma_took_idle(o.paths, o.paths, o.hs_path, path);
        lemma_streams_took_same(o.streams, Seq::empty());
        assert(fs.take(0) =~= Seq::<SpecFrame>::empty());
    }

    pub(super) proof fn lemma_frames_took_step(o: Connection, b: Connection, c: Connection, path: PathId, fs: Seq<SpecFrame>, x: int)
        requires
            Connection::frames_took(o, b, path, fs, x),
            0 <= x < fs.len(),
            paths_took(b.paths, c.paths, b.hs_path, path, seq![fs[x]]),
            streams_took(b.streams, c.streams, seq![fs[x]]),
            b.hs_path == o.hs_path,
            b.paths.ids() == o.paths.ids(),
            c.paths.ids() == b.paths.ids(),
        ensures
            Connection::frames_took(o, c, path, fs, x + 1),
    {
        reveal(Connection::frames_took);
        lemma_took_cat(o.paths, b.paths, c.paths, o.hs_path, path, fs.take(x), seq![fs[x]]);
        lemma_streams_took_trans(o.streams, b.streams, c.streams, fs.take(x), seq![fs[x]]);
        assert(fs.take(x) + seq![fs[x]] =~= fs.take(x + 1));
    }

    /// A step that received nothing (`streams_rx` for every set of frames, the empty one too) and left the connection open:
    /// the streams took no frame, or any frame `f` that carries no piece of a stream and ends none.
    pub(super) proof fn lemma_quiet_streams(a: Connection, b: Connection, f: SpecFrame)
        requires
            forall|src: ISet<SpecFrame>| #[trigger] Connection::streams_rx(a, b, src),
            b.phase_spec() is Open,
        ensures
            streams_took(a.streams, b.streams, Seq::empty()),
            !(f is Stream || f is ResetStream || f is StopSending) ==> streams_took(a.streams, b.streams, seq![f]),
    {
        assert(Connection::streams_rx(a, b, ISet::empty()));
        if let (Some(s0), Some(s1)) = (a.streams, b.streams) {
            lemma_took_quiet(s0, s1, Seq::empty());
            if !(f is Stream || f is ResetStream || f is StopSending) {
                lemma_took_quiet(s0, s1, seq![f]);
            }
        }
    }

    /// `lemma_quiet_streams` of a step that leaves the streams alone or closes.
    pub(super) proof fn lemma_cut_streams(a: Connection, b: Connection, f: SpecFrame)
        requires
            a.wf(),
            Connection::streams_cut(a, b),
            Connection::rx_ended(a, b),
            !(f is Stream || f is ResetStream || f is StopSending),
        ensures
            forall|src: ISet<SpecFrame>| #[trigger] Connection::streams_rx(a, b, src),
            Connection::ev_load(a, b) == 0,
            b.phase_spec() is Open ==> streams_took(a.streams, b.streams, seq![f]),
    {
        Connection::lemma_rx_cut(a, b);
        if b.phase_spec() is Open {
            Connection::lemma_quiet_streams(a, b, f);
        }
    }

    /// A frame that is no PATH frame, or no frame: the paths left alone.
    pub(super) proof fn lemma_quiet_took(a: Connection, b: Connection, path: PathId, f: SpecFrame)
        requires
            a.paths.wf(),
            Connection::rx_hush(a, b),
            paths_idle(a.paths, b.paths),
            b.paths.ids() == a.paths.ids(),
        ensures
            paths_took(a.paths, b.paths, a.hs_path, path, Seq::empty()),
            a.paths.has(path) && !(f is PathChallenge) && !(f is PathResponse) ==> paths_took(a.paths, b.paths, a.hs_path, path, seq![f]),
    {
        assert forall|q: PathId| q != a.hs_path && #[trigger] b.paths.has(q) && b.paths.state_spec(q) is Validated implies known_path(
            a.paths, q).state is Validated by {
            assert(a.paths.has(q));
        }
        lemma_took_idle(a.paths, b.paths, a.hs_path, path);
        if a.paths.has(path) && !(f is PathChallenge) && !(f is PathResponse) {
            assert(b.paths.has(path));
            lemma_took_other(a.paths, b.paths, a.hs_path, path, f);
        }
    }

    /// `on_frame_b`'s arms but ACK and PATH_RESPONSE: what each took of the streams and the paths (the paths of a
    /// PATH_CHALLENGE are `lemma_took_challenge`'s, and a CONNECTION_CLOSE leaves the connection closed).
    pub(super) proof fn lemma_arm_took(a: Connection, b: Connection, path: PathId, f: SpecFrame, src: ISet<SpecFrame>)
        requires
            a.wf(),
            a.paths.has(path),
            !is_stream_layer_frame(f) ==> Connection::streams_cut(a, b) && Connection::rx_ended(a, b),
            !(f is ConnectionClose) && !(f is PathChallenge) ==> Connection::rx_hush(a, b) && paths_idle(a.paths, b.paths) && b.paths.ids() == a.paths.ids(),
        ensures
            !is_stream_layer_frame(f) ==> Connection::streams_rx(a, b, src) && Connection::ev_load(a, b) == 0 && (
            b.phase_spec() is Open ==> streams_took(a.streams, b.streams, seq![f])),
            !(f is ConnectionClose) && !(f is PathChallenge) && !(f is PathResponse) ==> paths_took(a.paths, b.paths, a.hs_path, path, seq![f]),
    {
        reveal(parts::wf_parts);
        if !is_stream_layer_frame(f) {
            Connection::lemma_cut_streams(a, b, f);
        }
        if !(f is ConnectionClose) && !(f is PathChallenge) {
            Connection::lemma_quiet_took(a, b, path, f);
        }
    }

    /// The path admitted for a packet (`b`), then the packet.
    pub(super) proof fn lemma_admit_took(a: Connection, b: Connection, c: Connection, path: PathId, p: SpecPlain, t: bool)
        requires
            Connection::packet_took(a, b, path, p, false),
            Connection::packet_took(b, c, path, p, t),
            b.hs_path == a.hs_path,
            b.amp_grew(a),
            c.amp_grew(b),
        ensures
            Connection::packet_took(a, c, path, p, t),
    {
        reveal(Connection::packet_took);
        assert(crate::api_spec::ld_resp::gap(a.ld_run(), b.ld_run(), a.paths, b.paths, a.hs_path, path)) by {
            reveal(crate::api_spec::ld_resp::pkt_end);
        }
        crate::api_spec::ld_resp::lemma_end_before(a.ld_run(), b.ld_run(), c.ld_run(), a.paths, b.paths, c.paths, a.hs_path, path, p, t, c.now, c.peer_ack_tp_spec());
        let f2 = if t { p.frames } else { Seq::<SpecFrame>::empty() };
        lemma_took_cat(a.paths, b.paths, c.paths, a.hs_path, path, Seq::empty(), f2);
        lemma_streams_took_trans(a.streams, b.streams, c.streams, Seq::empty(), f2);
        assert(Seq::<SpecFrame>::empty() + f2 =~= f2);
        assert(b.recv(p.kind).received_pns() == a.recv(p.kind).received_pns());
        let (x, y) = (Seq::<(PacketKind, SpecFrame)>::empty(), if t { crate::api_spec::ld_frames::of_kind(p.kind, p.frames) } else { Seq::empty() });
        crate::api_spec::ld_frames::lemma_frames_cat(a.ld_run(), b.ld_run(), c.ld_run(), x, y, c.now, c.peer_ack_tp_spec());
        assert(x + y =~= y);
        assert forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == if t && k == p.kind {
            a.recv(k).received_pns().insert(p.pn)
        } else {
            a.recv(k).received_pns()
        } by {
            assert(b.recv(k).received_pns() == a.recv(k).received_pns());
        }
    }

    /// The frames, then the packet's record.
    pub(super) proof fn lemma_packet_took(a: Connection, b: Connection, c: Connection, path: PathId, p: SpecPlain)
        requires
            paths_took(a.paths, b.paths, a.hs_path, path, p.frames),
            paths_took(b.paths, c.paths, b.hs_path, path, Seq::empty()),
            streams_took(a.streams, b.streams, p.frames),
            streams_took(b.streams, c.streams, Seq::empty()),
            b.hs_path == a.hs_path,
            b.paths.ids() == a.paths.ids(),
            c.paths.ids() == b.paths.ids(),
            forall|k: PacketKind| #[trigger] b.recv(k) == a.recv(k),
            forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == if k == p.kind {
                b.recv(k).received_pns().insert(p.pn)
            } else {
                b.recv(k).received_pns()
            },
            !a.recv(p.kind).received_pns().contains(p.pn),
            c.now == a.now,
            c.idle == idle_after(a.idle, true, c.now),
            c.peer_tp == a.peer_tp,
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), c.ld_run(), crate::api_spec::ld_frames::of_kind(p.kind, p.frames), c.now, c.peer_ack_tp_spec()),
            p.kind is OneRtt && c.recv(p.kind).largest_spec() == Some(p.pn) ==> crate::api_spec::conn_paths::path_followed(c.paths, path, p.frames, c.peer_cids, c.hs_path),
            // Row mm-rec-paths: what `ld_resp::pkt_end` asks.
            a.paths.wf(),
            c.wf(),
            c.hs_path == a.hs_path,
            !(p.kind is OneRtt) ==> path == a.hs_path,
            crate::payload::frames_received(p.frames, p.kind),
            crate::api_spec::ld_resp::pkt_moved(a.ld_run(), c.ld_run(), a.paths, c.paths, a.hs_path, path, p.kind, p.frames, c.now, c.peer_ack_tp_spec()),
            c.paths.has(path),
            !(p.kind is OneRtt) ==> c.live(p.kind),
        ensures
            Connection::packet_took(a, c, path, p, true),
    {
        reveal(Connection::packet_took);
        if !(p.kind is OneRtt) {
            c.lemma_space_kept(p.kind);
        }
        if p.kind is Handshake {
            assert(c.recv(p.kind).received_pns().contains(p.pn));
            Connection::lemma_hs_seen_validated(c);
        }
        crate::api_spec::ld_resp::lemma_bounded(a.paths);
        crate::api_spec::ld_resp::lemma_end_of(a.ld_run(), c.ld_run(), a.paths, c.paths, a.hs_path, path, p, true, c.now, c.peer_ack_tp_spec());
        lemma_took_cat(a.paths, b.paths, c.paths, a.hs_path, path, p.frames, Seq::empty());
        lemma_streams_took_trans(a.streams, b.streams, c.streams, p.frames, Seq::empty());
        assert(p.frames + Seq::<SpecFrame>::empty() =~= p.frames);
        assert forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == if k == p.kind {
            a.recv(k).received_pns().insert(p.pn)
        } else {
            a.recv(k).received_pns()
        } by {
            assert(b.recv(k) == a.recv(k));
        }
    }

    /// A path admitted, or nothing: no packet's.
    pub(super) proof fn lemma_admitted_took(a: Connection, b: Connection, path: PathId, p: SpecPlain)
        requires
            a.paths.wf(),
            b.paths.wf(),
            paths_idle(a.paths, b.paths),
            streams_took(a.streams, b.streams, Seq::empty()),
            forall|q: PathId| #[trigger] b.paths.has(q) && b.paths.state_spec(q) is Validated ==> known_path(a.paths, q).state is Validated,
            forall|k: PacketKind| #[trigger] b.recv(k) == a.recv(k),
            b.now == a.now,
            b.idle == a.idle,
            b.peer_tp == a.peer_tp,
            crate::api_spec::ld_frames::ld_idle(a.ld_run(), b.ld_run()),
            // Row mm-rec-paths: no path goes, and one the table has gets no other beside it.
            forall|q: PathId| #[trigger] a.paths.has(q) ==> b.paths.has(q),
            a.paths.has(path) ==> b.paths.ids() == a.paths.ids(),
            crate::api_spec::ld_resp::gap_path(a.ld_run(), b.ld_run(), a.paths, b.paths, path),
            crate::path::stays_home(a.paths, b.paths),
        ensures
            Connection::packet_took(a, b, path, p, false),
    {
        reveal(Connection::packet_took);
        crate::api_spec::ld_frames::lemma_frames_nil(a.ld_run(), b.ld_run(), Seq::empty(), b.now, b.peer_ack_tp_spec());
        lemma_took_idle(a.paths, b.paths, a.hs_path, path);
        crate::api_spec::ld_resp::lemma_bounded(a.paths);
        crate::api_spec::ld_resp::lemma_end_of(a.ld_run(), b.ld_run(), a.paths, b.paths, a.hs_path, path, p, false, b.now, b.peer_ack_tp_spec());
    }

    /// The datagram `ps` received on `path` moved `o` to `self`: `took` marks the packets processed, each with a number new
    /// to its space, and no other number was recorded; the path table (`paths_took`) and the streams (`streams_took`,
    /// streams/took.rs) took their frames, all of them, in order.
    #[verifier::opaque]
    pub open(super) spec fn dgram_took(&self, o: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
        &&& paths_took(o.paths, self.paths, o.hs_path, path, taken_frames(ps, took))
        &&& streams_took(o.streams, self.streams, taken_frames(ps, took))
        &&& forall|k: PacketKind, pn: u64| #[trigger] self.recv(k).received_pns().contains(pn) <==> o.recv(k).received_pns().contains(pn)
            || took_pn(ps, took, k, pn)
        &&& forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> !o.recv(ps[i].kind).received_pns().contains(ps[i].pn)
        &&& forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] ==> !(ps[i].kind == ps[j].kind
            && ps[i].pn == ps[j].pn)
        // RFC 9002 A.7: loss recovery took their ACK frames, and no other, in order (ld_frames.rs).
        &&& crate::api_spec::ld_frames::ld_frames(o.ld_run(), self.ld_run(), crate::api_spec::ld_frames::taken_kinds(ps, took), self.now, self.peer_ack_tp_spec())
        // RFC 9000 §10.1: the idle timer restarts if one was processed, and only then.
        &&& self.idle == idle_after(o.idle, took.contains(true), self.now)
        // Row mm-rec-paths: ... and both, packet after packet (api_spec/ld_resp.rs).
        &&& crate::api_spec::ld_resp::dgram_moved(o.ld_run(), self.ld_run(), o.paths, self.paths, o.hs_path, path, ps, took, self.now, self.peer_ack_tp_spec())
    }

    /// `dgram_took`'s step for one packet `p`: processed and recorded (`t`), or dropped.
    #[verifier::opaque]
    pub(super) open(super) spec fn packet_took(o: Connection, c: Connection, path: PathId, p: SpecPlain, t: bool) -> bool {
        &&& paths_took(o.paths, c.paths, o.hs_path, path, if t { p.frames } else { Seq::empty() })
        &&& streams_took(o.streams, c.streams, if t { p.frames } else { Seq::empty() })
        &&& forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == if t && k == p.kind {
            o.recv(k).received_pns().insert(p.pn)
        } else {
            o.recv(k).received_pns()
        }
        &&& t ==> !o.recv(p.kind).received_pns().contains(p.pn)
        // RFC 9000 §9.3: the newest packet, unless it only probed, takes the connection to its path.
        &&& t && p.kind is OneRtt && c.recv(p.kind).largest_spec() == Some(p.pn) ==> crate::api_spec::conn_paths::path_followed(c.paths, path, p.frames, c.peer_cids, c.hs_path)
        &&& c.now == o.now && c.peer_tp == o.peer_tp
        // RFC 9000 §10.1: a packet processed restarts the idle timer, and one dropped does not.
        &&& c.idle == idle_after(o.idle, t, c.now)
        &&& crate::api_spec::ld_frames::ld_frames(o.ld_run(), c.ld_run(), if t { crate::api_spec::ld_frames::of_kind(p.kind, p.frames) } else { Seq::empty() }, c.now, c.peer_ack_tp_spec())
        // Row mm-rec-paths: a gap, then recovery and the paths as the packet moves them (api_spec/ld_resp.rs).
        &&& crate::api_spec::ld_resp::pkt_end(o.ld_run(), c.ld_run(), o.paths, c.paths, o.hs_path, path, p, t, c.now, c.peer_ack_tp_spec())
    }

    pub(super) proof fn lemma_took_nil(o: Connection, path: PathId, ps: Seq<SpecPlain>)
        requires
            o.paths.wf(),
        ensures
            o.dgram_took(o, path, ps, Seq::empty()),
            forall|p: SpecPlain| #[trigger] Connection::packet_took(o, o, path, p, false),
    {
            reveal(Connection::dgram_took);
        reveal(Connection::packet_took);
        lemma_took_idle(o.paths, o.paths, o.hs_path, path);
        lemma_streams_took_same(o.streams, Seq::empty());
        assert(taken_frames(ps, Seq::<bool>::empty()) =~= Seq::<SpecFrame>::empty());
        crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
        crate::api_spec::ld_frames::lemma_frames_nil(o.ld_run(), o.ld_run(), Seq::empty(), o.now, o.peer_ack_tp_spec());
        crate::api_spec::ld_resp::lemma_bounded(o.paths);
        crate::api_spec::ld_resp::lemma_gap_refl(o.ld_run(), o.paths, o.hs_path, path);
        crate::api_spec::ld_resp::lemma_dgram_quiet(o.ld_run(), o.ld_run(), o.paths, o.paths, o.hs_path, path, ps, Seq::<bool>::empty(), o.now, o.peer_ack_tp_spec());
        assert forall|p: SpecPlain| #[trigger] Connection::packet_took(o, o, path, p, false) by {
            crate::api_spec::ld_resp::lemma_end_of(o.ld_run(), o.ld_run(), o.paths, o.paths, o.hs_path, path, p, false, o.now, o.peer_ack_tp_spec());
        }
    }

    pub(super) proof fn lemma_took_step(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
        requires
            b.dgram_took(o, path, ps, took),
            took.len() < ps.len(),
            Connection::packet_took(b, c, path, ps[took.len() as int], t),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
            c.amp_grew(b),
            c.paths.wf(),
        ensures
            c.dgram_took(o, path, ps, took.push(t)),
    {
        reveal(Connection::dgram_took);
        reveal(Connection::packet_took);
        crate::api_spec::ld_resp::lemma_bounded(c.paths);
        crate::api_spec::ld_resp::lemma_dgram_step(o.ld_run(), b.ld_run(), c.ld_run(), o.paths, b.paths, c.paths, o.hs_path, path, ps, took, t, c.now, c.peer_ack_tp_spec());
        let n = took.len() as int;
        let took2 = took.push(t);
        let p = ps[n];
        assert(took2.drop_last() =~= took);
        assert(took2.contains(true) == (took.contains(true) || t)) by {
            if took2.contains(true) {
                let i = took2.index_of(true);
                assert(i < n ==> took[i]);
            }
            if took.contains(true) {
                assert(took2[took.index_of(true)]);
            }
            assert(took2[n] == t);
        }
        let f2 = if t { p.frames } else { Seq::<SpecFrame>::empty() };
        assert(taken_frames(ps, took2) =~= taken_frames(ps, took) + f2);
        crate::api_spec::ld_frames::lemma_kinds_push(ps, took, t);
        crate::api_spec::ld_frames::lemma_frames_cat(o.ld_run(), b.ld_run(), c.ld_run(), crate::api_spec::ld_frames::taken_kinds(ps, took), if t { crate::api_spec::ld_frames::of_kind(p.kind, p.frames) } else { Seq::empty() }, c.now, c.peer_ack_tp_spec());
        lemma_took_cat(o.paths, b.paths, c.paths, o.hs_path, path, taken_frames(ps, took), f2);
        lemma_streams_took_trans(o.streams, b.streams, c.streams, taken_frames(ps, took), f2);
        assert forall|k: PacketKind, pn: u64| #[trigger] c.recv(k).received_pns().contains(pn) <==> o.recv(k).received_pns().contains(pn)
            || took_pn(ps, took2, k, pn) by {
            assert(b.recv(k).received_pns().contains(pn) <==> o.recv(k).received_pns().contains(pn) || took_pn(ps, took, k, pn));
            if took_pn(ps, took, k, pn) {
                let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == k && ps[i].pn == pn;
                assert(took2[i]);
            }
            if t && k == p.kind && pn == p.pn {
                assert(took2[n]);
            }
            if took_pn(ps, took2, k, pn) {
                let i = choose|i: int| 0 <= i < took2.len() && #[trigger] took2[i] && ps[i].kind == k && ps[i].pn == pn;
                if i < n {
                    assert(took[i]);
                }
            }
        }
        assert forall|i: int| 0 <= i < took2.len() && #[trigger] took2[i] implies !o.recv(ps[i].kind).received_pns().contains(ps[i].pn) by {
            if i < n {
                assert(took[i]);
            } else {
                assert(!b.recv(p.kind).received_pns().contains(p.pn));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < took2.len() && #[trigger] took2[i] && #[trigger] took2[j] implies !(ps[i].kind
            == ps[j].kind && ps[i].pn == ps[j].pn) by {
            assert(took[i]);
            if j < n {
                assert(took[j]);
            } else if ps[i].kind == p.kind && ps[i].pn == p.pn {
                assert(took_pn(ps, took, p.kind, p.pn));
                assert(b.recv(p.kind).received_pns().contains(p.pn));
            }
        }
    }

    /// The packets after a stop that left the connection open (no room for the path) are not taken.
    pub(super) proof fn lemma_took_pad(o: Connection, b: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<bool>)
        requires
            b.dgram_took(o, path, ps, took),
            took.len() + more.len() <= ps.len(),
            forall|i: int| 0 <= i < more.len() ==> !#[trigger] more[i],
            b.paths.wf(),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
        ensures
            b.dgram_took(o, path, ps, took + more),
        decreases more.len(),
    {
        if more.len() == 0 {
            assert(took + more =~= took);
        } else {
            let m = more.drop_last();
            assert forall|i: int| 0 <= i < m.len() implies !#[trigger] m[i] by {
                assert(!more[i]);
            }
            Connection::lemma_took_pad(o, b, path, ps, took, m);
            Connection::lemma_took_nil(b, path, ps);
            assert(Connection::packet_took(b, b, path, ps[(took + m).len() as int], false));
            b.lemma_grew_same(b);
            Connection::lemma_took_step(o, b, b, path, ps, took + m, false);
            assert(!more[m.len() as int]);
            assert((took + m).push(false) =~= took + more);
        }
    }

    /// The datagram's count on its path (`arrive`) before the packets.
    pub(super) proof fn lemma_took_arrive(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
        requires
            o.paths.wf(),
            b.paths.wf(),
            paths_idle(o.paths, b.paths),
            streams_took(o.streams, b.streams, Seq::empty()),
            b.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == o.paths.state_spec(q),
            forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == o.recv(k).received_pns(),
            b.hs_path == o.hs_path,
            b.rs == o.rs,
            b.idle == o.idle,
            c.dgram_took(b, path, ps, took),
            c.amp_grew(b),
            crate::path::stays_home(o.paths, b.paths),
        ensures
            c.dgram_took(o, path, ps, took),
    {
        reveal(Connection::dgram_took);
        lemma_took_idle(o.paths, b.paths, o.hs_path, path);
        crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
        assert(crate::api_spec::ld_resp::gap(o.ld_run(), b.ld_run(), o.paths, b.paths, o.hs_path, path));
        crate::api_spec::ld_resp::lemma_dgram_before(o.ld_run(), b.ld_run(), c.ld_run(), o.paths, b.paths, c.paths, o.hs_path, path, ps, took, c.now, c.peer_ack_tp_spec());
        lemma_took_cat(o.paths, b.paths, c.paths, o.hs_path, path, Seq::empty(), taken_frames(ps, took));
        lemma_streams_took_trans(o.streams, b.streams, c.streams, Seq::empty(), taken_frames(ps, took));
        assert(Seq::<SpecFrame>::empty() + taken_frames(ps, took) =~= taken_frames(ps, took));
    }
}

} // verus!
