//! What `master::rests` refuses of a connection that began: a server that waits with no control stream opened though the handshake is complete
//! (RFC 9114 §6.2.1), with a path the client moved to, or left, unasked (RFC 9000 §9.3), or with CRYPTO data or a probe of the handshake still owed.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::{free, lemma_free_up, owing};
#[cfg(verus_keep_ghost)]
use crate::critic::rests::lemma_waited_owing_rejects;
#[cfg(verus_keep_ghost)]
use crate::critic::slept::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// HTTP/3 wrote nothing on stream 3.
pub proof fn lemma_waited_unsettled_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        free(h.take(at), cfg, l, l.acts.take(i)),
        !answered(h.take(at), cfg, l, l.acts.take(i), 3),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_control_due(g, cfg, l, a, until);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Control);
}

proof fn lemma_control_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
    ensures
        owes(h, cfg, l, a, until, Duty::Control),
{
    lemma_free_up(h, cfg, l, a);
    crate::critic::debt::lemma_control_debt(h, cfg, l, a, until);
    reveal(owing);
}

/// A challenge the server owes; past the handshake, CRYPTO data or a probe of the handshake's packets; or such a probe before that, the
/// client's address validated, or room left by what came from there.
pub proof fn lemma_waited_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        owing(h.take(at), cfg, l, l.acts.take(i), until, d),
        (d matches Duty::Challenge(x) && !owes_wide(h.take(at), cfg, l, l.acts.take(i), x)) || past_handshake(h.take(at), cfg, l, l.acts.take(i), d) || under_way(h.take(at), cfg, l, l.acts.take(i), d) || early(
            h.take(at),
            cfg,
            l,
            l.acts.take(i),
            d,
        ),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    assert(owes(g, cfg, l, a, until, d)) by {
        reveal(owing);
    }
    assert(lifted(g, cfg, l, a, d));
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, d);
}

} // verus!
