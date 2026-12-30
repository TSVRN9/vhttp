//! A server that is never idle (docs/areas, mastercheck): what the statement asks of it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

/// From the `m`-th clock read to the `n`-th the connection has `d` to do, and none of the bytes it owes goes out meanwhile.
pub open spec fn long_debt(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty) -> bool {
    let c = clocks(h);
    &&& 0 <= m <= n < c.len()
    &&& forall|k: int| m <= k <= n ==> #[trigger] in_debt(h, cfg, ls[j], c[k], d)
    &&& d is Stream || d is Crypto ==> !sent_between(h, cfg, ls[j], c[m], c[n])
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a HANDSHAKE_DONE
//# frame as soon as the handshake is complete.
/// MM-74 (fixed): a server was excused by one clock read at which something else, a response half sent or a full window, held `d`
/// back. Now the turns in which it could have done `d` count, whatever held it back in others of the same stretch.
pub proof fn lemma_excused_by_others_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        0 <= j < ls.len(),
        long_debt(h, cfg, ls, j, m, n, d),
        chances(h, cfg, ls, j, m, n, d) > stall_turns() * rounds(cfg, d),
    ensures
        !accounts(h, cfg, ls),
{
    assert(!moves(h, cfg, ls, j, m, n, d));
}

/// No turn from the `m`th clock read up to the `n`th was unlucky. Closed where it is only passed on: open, its triggers feed each other.
#[verifier::opaque]
pub open spec fn all_lucky(h: Seq<Ev>, ls: Seq<Life>, m: int, n: int) -> bool {
    forall|k: int, q: int| m <= k < n && #[trigger] clocks(h)[k] <= q < clocks(h)[k + 1] ==> !#[trigger] unlucky(h, ls, q)
}

/// No turn from the `m`th clock read up to the `n`th may leave `d` (`may_leave`): none of them one for a duty that is no new connection ID.
#[verifier::opaque]
pub open spec fn none_left(h: Seq<Ev>, ls: Seq<Life>, j: int, m: int, n: int, d: Duty) -> bool {
    forall|k: int| m <= k < n ==> !(until_tick(ls[j], #[trigger] clocks(h)[k]) matches Some(a) && may_leave(h.take(clocks(h)[k]), ls, a, d))
}

/// Every turn of a stretch in which `d` is owed, and no pool was at fault, counts.
proof fn lemma_all_count(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        0 <= m <= n < clocks(h).len(),
        forall|k: int| m <= k < n ==> #[trigger] owes_at(h, cfg, ls[j], clocks(h)[k], d),
        all_lucky(h, ls, m, n),
        none_left(h, ls, j, m, n, d),
    ensures
        chances(h, cfg, ls, j, m, n, d) == n - m,
    decreases n - m,
{
    hide(owes_at);
    reveal(all_lucky);
    reveal(none_left);
    if m < n {
        lemma_all_count(h, cfg, ls, j, m, n - 1, d);
        assert(owes_at(h, cfg, ls[j], clocks(h)[n - 1], d));
        assert(clocks(h)[(n - 1) + 1] == clocks(h)[n]);
    }
}

/// MM-64 (fixed): a server that is never idle ignores a whole request, or a due ACK, probe or close, while it does other things.
#[verifier::spinoff_prover]
pub proof fn lemma_never_answered_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        0 <= j < ls.len(),
        0 <= m && n == m + stall_turns() * rounds(cfg, d) + 1 && n < clocks(h).len(),
        !(d is Stream) && !(d is Crypto),
        forall|k: int| m <= k <= n ==> #[trigger] owes_at(h, cfg, ls[j], clocks(h)[k], d),
        all_lucky(h, ls, m, n),
        // a new connection ID: no draw of the stretch matched a first choice of a connection then alive
        none_left(h, ls, j, m, n, d),
    ensures
        !accounts(h, cfg, ls),
{
    lemma_all_count(h, cfg, ls, j, m, n, d);
    lemma_all_owed(h, cfg, ls[j], m, n, d);
    lemma_excused_by_others_rejects(h, cfg, ls, j, m, n, d);
}

/// Act `i` sends no STREAM and no CRYPTO frame, if it sends at all: PINGs, credit, acknowledgements.
pub open spec fn no_bytes(h: Seq<Ev>, l: Life, i: int) -> bool {
    l.acts[i] matches Act::Sent { at, ps, .. } ==> forall|n: int| 0 <= n < frames_of(0, ev_peer(h[at]), ps).len() ==> !((
    #[trigger] frames_of(0, ev_peer(h[at]), ps)[n]).f is Stream) && !(frames_of(0, ev_peer(h[at]), ps)[n].f is Crypto)
}

proof fn lemma_all_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, n: int, d: Duty)
    requires
        forall|k: int| m <= k <= n ==> #[trigger] owes_at(h, cfg, l, clocks(h)[k], d),
    ensures
        forall|k: int| m <= k <= n ==> #[trigger] in_debt(h, cfg, l, clocks(h)[k], d),
{
    assert forall|k: int| m <= k <= n implies #[trigger] in_debt(h, cfg, l, clocks(h)[k], d) by {
        assert(owes_at(h, cfg, l, clocks(h)[k], d));
    }
}

proof fn lemma_no_bytes_pay_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        no_bytes(h, l, i),
    ensures
        !sent_owed(h, cfg, l, i),
{
    hide(debt);
}

proof fn lemma_none_between(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: int, y: int)
    requires
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] no_bytes(h, l, i) || !(x < l.acts[i]->Sent_at < y),
    ensures
        !sent_between(h, cfg, l, x, y),
{
    assert forall|i: int| 0 <= i < l.acts.len() && #[trigger] sent_owed(h, cfg, l, i) implies !(x < l.acts[i]->Sent_at < y) by {
        if no_bytes(h, l, i) {
            lemma_no_bytes_pay_none(h, cfg, l, i);
        }
    }
}

/// What is owed at every read, while no bytes go out, is owed the whole stretch.
proof fn lemma_long(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        0 <= m <= n < clocks(h).len(),
        forall|k: int| m <= k <= n ==> #[trigger] owes_at(h, cfg, ls[j], clocks(h)[k], d),
        forall|i: int| 0 <= i < ls[j].acts.len() ==> #[trigger] no_bytes(h, ls[j], i) || !(clocks(h)[m] < ls[j].acts[i]->Sent_at < clocks(h)[n]),
    ensures
        long_debt(h, cfg, ls, j, m, n, d),
{
    lemma_all_owed(h, cfg, ls[j], m, n, d);
    lemma_none_between(h, cfg, ls[j], clocks(h)[m], clocks(h)[n]);
}

/// MM-94 (fixed): a server that is never idle owes a response (or its handshake flight) for ever, and sends a PING, an ACK or credit now
/// and then: any datagram counted as progress. Only bytes that are owed do.
#[verifier::spinoff_prover]
pub proof fn lemma_pings_are_no_progress_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, d: Duty)
    requires
        0 <= j < ls.len(),
        d is Stream || d is Crypto,
        0 <= m && n == m + stall_turns() * rounds(cfg, d) + 1 && n < clocks(h).len(),
        forall|k: int| m <= k <= n ==> #[trigger] owes_at(h, cfg, ls[j], clocks(h)[k], d),
        all_lucky(h, ls, m, n),
        forall|i: int| 0 <= i < ls[j].acts.len() ==> #[trigger] no_bytes(h, ls[j], i) || !(clocks(h)[m] < ls[j].acts[i]->Sent_at < clocks(h)[n]),
    ensures
        !accounts(h, cfg, ls),
{
    lemma_long(h, cfg, ls, j, m, n, d);
    assert(none_left(h, ls, j, m, n, d)) by {
        reveal(none_left);
    }
    lemma_all_count(h, cfg, ls, j, m, n, d);
    lemma_excused_by_others_rejects(h, cfg, ls, j, m, n, d);
}

/// Nor do bytes that the client has already, or that wait in a packet not lost: what a frame pays must be owed still.
pub proof fn lemma_same_bytes_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        l.acts[i] is Sent,
        forall|n: int, d: Duty| #[trigger] pays(frames_of(0, ev_peer(h[l.acts[i]->Sent_at]), l.acts[i]->Sent_ps)[n], d) ==> !debt(h, cfg, l, l.acts.take(i), None, d),
    ensures
        !sent_owed(h, cfg, l, i),
{
}

/// MM-75 (fixed), which was too strict: a client that sends the challenge `x` in every packet was one debt never paid. Each packet's
/// is its own now (act `n`), and the answer act `m` sent ends it.
pub proof fn lemma_answered_late_rejects(h: Seq<Ev>, a: Seq<Act>, n: int, m: int, x: Seq<u8>)
    requires
        0 <= n < m < a.len(),
        a[n] is Opened,
        a[m] matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == ev_peer(h[a[n]->Opened_at]) && times_in(
            frames_of(0, ev_peer(h[at]), ps),
            SpecFrame::PathResponse(x),
        ) > 0,
    ensures
        !owes_echo(h, a, n, x),
{
}

/// MM-66 (fixed): `unlucky` excused a turn whose pool held too few IDs not in use "already", but looked for them among all the
/// acts there ever are, so that a server could leave a datagram unread and issue the turn's draws afterwards. What was not known
/// when the turn began is no excuse now, whatever becomes of it.
pub proof fn lemma_excused_later_rejects(h: Seq<Ev>, ls: Seq<Life>, r: int)
    requires
        h[r] is Rand,
        all_fresh(h, ls, r, crate::io::first_of(ev_rand(h[r]))),
        all_fresh(h, ls, r, crate::io::second_of(ev_rand(h[r]))),
        !pools_clash(crate::io::first_of(ev_rand(h[r])), crate::io::second_of(ev_rand(h[r]))),
    ensures
        !unlucky(h, ls, r),
{
    lemma_all_fresh(h, ls, r, crate::io::first_of(ev_rand(h[r])));
    lemma_all_fresh(h, ls, r, crate::io::second_of(ev_rand(h[r])));
}

/// Pool `p` holds distinct IDs, none known when the turn of `h[r]` began.
pub open spec fn all_fresh(h: Seq<Ev>, ls: Seq<Life>, r: int, p: Seq<u8>) -> bool {
    &&& forall|c: int| 0 <= c < n_cands() ==> !#[trigger] id_known(h, ls, r, cand(p, c))
    &&& forall|c: int, c2: int| 0 <= c < n_cands() && 0 <= c2 < n_cands() && c != c2 ==> #[trigger] cand(p, c) != #[trigger] cand(p, c2)
}

proof fn lemma_all_fresh(h: Seq<Ev>, ls: Seq<Life>, r: int, p: Seq<u8>)
    requires
        all_fresh(h, ls, r, p),
    ensures
        !few_fresh(h, ls, r, p),
{
    reveal(few_fresh);
    let bad = vstd::set_lib::set_int_range(0, n_cands()).filter(
        |c: int| id_known(h, ls, r, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c),
    );
    assert(bad =~= Set::<int>::empty());
}

} // verus!
