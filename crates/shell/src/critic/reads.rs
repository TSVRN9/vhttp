//! What the lives' `Read` and `Reply` acts are held to (`h3_run.rs`): the acts of an open connection say what HTTP/3 read and answered,
//! so one left out, too short, or doubled is refused.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::h3_run::*;
use crate::master::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// HTTP/3 of the open connection `q` read further of stream `id` than the acts `a` say: a `Read` was left out, or says too little.
pub proof fn lemma_read_left_out_rejects(a: Seq<Act>, q: SpecQuicServer, id: u64)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        id % 2 == 0,
        h3_read(a, id) != h3s_read(q.h3s, id),
    ensures
        !h3_at(a, q),
{
    reveal(h3_at);
    assert(!says_of(a, q, id));
}

/// With the last `Read` of a stream dropped, the acts no longer say what was read.
pub proof fn lemma_last_read_dropped_rejects(a: Seq<Act>, q: SpecQuicServer, id: u64, n: nat, fin: bool)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        id % 2 == 0,
        h3_read(a, id) != (n, fin),
        h3_at(a.push(Act::Read { id, n, fin }), q),
    ensures
        !h3_at(a, q),
{
    let b = a.push(Act::Read { id, n, fin });
    assert(b.drop_last() =~= a);
    assert(h3_read(b, id) == (n, fin));
    reveal(h3_at);
    assert(says_of(b, q, id));
    assert(!says_of(a, q, id));
}

/// A response was written on request stream `id`, and no `Reply` says so; or a `Reply` where none was.
pub proof fn lemma_reply_left_out_rejects(a: Seq<Act>, q: SpecQuicServer, id: u64)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        was_replied(a, id) != out_of(q).contains_key(id),
    ensures
        !h3_at(a, q),
{
    reveal(h3_at);
    assert(!says_of(a, q, id));
}

/// The same `Read` twice in a row is refused: the second reads nothing.
pub proof fn lemma_read_twice_rejects(h: Seq<Ev>, a: Seq<Act>, i: int, id: u64, n: nat, fin: bool)
    requires
        0 <= i,
        i + 1 < a.len(),
        a[i] == (Act::Read { id, n, fin }),
        a[i + 1] == a[i],
    ensures
        !reads_well(h, a),
{
    let b = a.take(i + 1);
    assert(b.last() == a[i]);
    assert(h3_read(b, id) == (n, fin));
    reveal(reads_well);
    assert(!read_well(h, a, i + 1));
}

/// A `Read` of bytes that no packet carried is refused.
pub proof fn lemma_read_unheard_rejects(h: Seq<Ev>, a: Seq<Act>, i: int, id: u64, n: nat, fin: bool)
    requires
        0 <= i < a.len(),
        a[i] == (Act::Read { id, n, fin }),
        n > bytes_in(frames_in(h, a.take(i)), id).len(),
    ensures
        !reads_well(h, a),
{
    reveal(reads_well);
    assert(!read_well(h, a, i));
}

/// A life that is `life_ok` has `reads_heard`.
pub proof fn lemma_life_reads(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        reads_heard(h, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(
        h,
        l.acts.take(i),
        id,
        n,
        fin,
    )) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
    }
}

/// A history with a life that read bytes no packet carried is refused.
pub proof fn lemma_unheard_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, id: u64, n: nat, fin: bool)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] == (Act::Read { id, n, fin }),
        n > bytes_in(frames_in(h, ls[j].acts.take(i)), id).len() || fin && !ended_at(frames_in(h, ls[j].acts.take(i)), id, n),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!reads_heard(h, ls[j]));
}

} // verus!
