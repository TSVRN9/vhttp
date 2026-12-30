//! `client_reset::acts_reset`, the clause of `accounts_proved` for the client's Stateless Resets (RFC 9000 §10.3.1): `life_ok` asks no
//! less, and `accounts_proved` refuses a history in which a connection ended for a datagram that was no reset of it, or two for one.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::*;
use crate::master::*;
use crate::theorem::*;
use quic::frame::SpecFrame;

verus! {

/// Nor does it of one act.
proof fn lemma_act_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        act_ok(h, cfg, l, a, Act::Reset { at }),
    ensures
        this_turns(h, a, at) && (reset_ok(h, a, at) || reset_shut_ok(h, cfg, l, a, at)),
{
}

/// The clause asks nothing `life_ok` does not.
pub proof fn lemma_life_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        acts_reset(h, cfg, l),
{
    hide(act_ok);
    reveal(acts_reset);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Reset { at } ==> this_turns(h, l.acts.take(i), at)
        && (reset_ok(h, l.acts.take(i), at) || reset_shut_ok(h, cfg, l, l.acts.take(i), at))) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        if let Act::Reset { at } = l.acts[i] {
            lemma_act_reset(h, cfg, l, l.acts.take(i), at);
        }
    }
}

/// A connection that ended for a datagram that does not reset it, whatever the server says it took it for.
pub proof fn lemma_no_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Reset { at } && (forall|to: Addr| !#[trigger] is_reset_to(h, ls[j].acts.take(i), ev_data(h[at]), to))
            && !reset_shut_ok(h, cfg, ls[j], ls[j].acts.take(i), at),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!acts_reset(h, cfg, ls[j])) by {
        reveal(acts_reset);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// The token of an ID that the connection had sent nothing to.
pub proof fn lemma_unused_id_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Reset,
        forall|n: int, c: Seq<u8>, to: Addr| 0 <= n < i ==> !#[trigger] sent_with(h, ls[j].acts[n], c, to),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(i);
    let d = ev_data(h[ls[j].acts[i]->Reset_at]);
    assert forall|to: Addr| !#[trigger] is_reset_to(h, a, d, to) && !is_held_to(h, a, d, to) by {
        assert forall|n: int, c: Seq<u8>| 0 <= n < a.len() implies !#[trigger] sent_with(h, a[n], c, to) by {
            assert(a[n] == ls[j].acts[n]);
        }
    }
    lemma_no_reset_rejects(h, cfg, ls, j, i);
}

/// The frames that the first acts took in are the first of those taken in.
proof fn lemma_in_first(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        frames_in(h, a.take(n)).is_prefix_of(frames_in(h, a)),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        lemma_in_first(h, b, n);
        assert(b.take(n) =~= a.take(n));
    }
}

/// An ID that was retired before the end was retired.
proof fn lemma_by_end_retired(h: Seq<Ev>, a: Seq<Act>, seq: u64)
    requires
        retired_by_end(h, a, seq),
    ensures
        we_retired(h, a, seq),
{
    if times_in(frames_out(h, a), SpecFrame::RetireConnectionId(seq)) == 0 {
        let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Opened && told_below(h, a.take(n), seq);
        lemma_in_first(h, a, n);
        let early = frames_in(h, a.take(n));
        let k = choose|k: int| 0 <= k < early.len() && ((#[trigger] early[k]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. }
            && seq < retire_prior_to);
        assert(early[k] == frames_in(h, a)[k]);
    }
}

/// The token of an ID that was retired before the last packet resets nothing, whether or not the connection had ended.
pub proof fn lemma_retired_before_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Reset { at } && ({
            let (a, d) = (ls[j].acts.take(i), ev_data(h[at]));
            forall|k: int| 0 <= k < frames_in(h, a).len() ==> ((#[trigger] frames_in(h, a)[k]).f matches SpecFrame::NewConnectionId {
                reset_token,
                ..
            } && reset_token == d.skip(d.len() - 16) ==> retired_by_end(h, a, frames_in(h, a)[k].f->NewConnectionId_seq))
        }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let at = ls[j].acts[i]->Reset_at;
    let (a, d) = (ls[j].acts.take(i), ev_data(h[at]));
    assert forall|to: Addr| !#[trigger] is_reset_to(h, a, d, to) && !is_held_to(h, a, d, to) by {
        if is_reset_to(h, a, d, to) {
            let k = choose|k: int| 0 <= k < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[k]).f matches SpecFrame::NewConnectionId {
                seq,
                cid,
                reset_token,
                ..
            } && reset_token == d.skip(d.len() - 16) && !we_retired(h, a, seq) && exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to));
            lemma_by_end_retired(h, a, frames_in(h, a)[k].f->NewConnectionId_seq);
        }
    }
    lemma_no_reset_rejects(h, cfg, ls, j, i);
}

/// `reset_ok` rejects, and `act_ok` still takes, the reset in the corner: the connection gave a reason to close with its last packet,
/// behind which that packet asks for the ID to be retired. An open
/// connection would check the token no more; one that had ended there still does, and its `Reset` is taken.
pub proof fn lemma_behind_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, m: int, i: int, n: int, k: int, to: Addr)
    requires
        a.len() > 0 && a.last() is Opened,
        this_turns(h, a, at),
        0 <= at < h.len() && h[at] is Recv && ev_data(h[at]).len() >= 21,
        shut_from(h, cfg, l, a, m),
        // the ID, given and sent to
        0 <= i < frames_in(h, a).len(),
        frames_in(h, a)[i].f matches SpecFrame::NewConnectionId { reset_token, .. } && reset_token == ev_data(h[at]).skip(ev_data(h[at]).len() - 16),
        0 <= n < a.len() && sent_with(h, a[n], frames_in(h, a)[i].f->NewConnectionId_cid, to),
        // neither by us nor by what came before the last packet was it retired
        times_in(frames_out(h, a), SpecFrame::RetireConnectionId(frames_in(h, a)[i].f->NewConnectionId_seq)) == 0,
        !told_below(h, a.drop_last(), frames_in(h, a)[i].f->NewConnectionId_seq),
        // the last asks for it, and no other frame gives the token
        0 <= k < frames_in(h, a).len() && (frames_in(h, a)[k].f matches SpecFrame::NewConnectionId { retire_prior_to, .. }
            && frames_in(h, a)[i].f->NewConnectionId_seq < retire_prior_to),
        forall|x: int| 0 <= x < frames_in(h, a).len() ==> ((#[trigger] frames_in(h, a)[x]).f matches SpecFrame::NewConnectionId {
            reset_token,
            ..
        } && reset_token == ev_data(h[at]).skip(ev_data(h[at]).len() - 16) ==> frames_in(h, a)[x].f->NewConnectionId_seq == frames_in(h, a)[i].f->NewConnectionId_seq),
    ensures
        !reset_ok(h, a, at),
        act_ok(h, cfg, l, a, Act::Reset { at }),
{
    let (d, s) = (ev_data(h[at]), frames_in(h, a)[i].f->NewConnectionId_seq);
    assert(!retired_by_end(h, a, s)) by {
        if exists|x: int| 0 <= x < a.len() && (#[trigger] a[x]) is Opened && told_below(h, a.take(x), s) {
            let x = choose|x: int| 0 <= x < a.len() && (#[trigger] a[x]) is Opened && told_below(h, a.take(x), s);
            let b = a.drop_last();
            lemma_in_first(h, b, x);
            assert(b.take(x) =~= a.take(x));
            let early = frames_in(h, a.take(x));
            let y = choose|y: int| 0 <= y < early.len() && ((#[trigger] early[y]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. }
                && s < retire_prior_to);
            assert(early[y] == frames_in(h, b)[y]);
        }
    }
    assert(is_held_to(h, a, d, to));
    assert forall|t: Addr| !#[trigger] is_reset_to(h, a, d, t) by {
        assert(we_retired(h, a, s));
    }
}

/// One datagram, two connections reset.
pub proof fn lemma_two_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, m: int, at: int)
    requires
        0 <= j < ls.len() && 0 <= k < ls.len() && j != k,
        0 <= i < ls[j].acts.len() && ls[j].acts[i] == (Act::Reset { at }),
        0 <= m < ls[k].acts.len() && ls[k].acts[m] == (Act::Reset { at }),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(takes(ls[j].acts[i], at) && takes(ls[k].acts[m], at));
    assert(!owned_once(ls));
}

} // verus!
