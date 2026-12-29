//! The further passes over a datagram behind a packet in error that did not end the connection (RFC 9000 §12.2; `api_spec::passes`): each packet opened
//! alone and handed to the connection. Each pass starts where the last ended, so all of them together cost no more than the bytes they go over.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::ConnApi;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
use crate::api::cost::*;
#[cfg(verus_keep_ghost)]
use crate::api::p4d::*;
use crate::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::{lemma_v_room_mono, v_crypto_room};
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::opened::packet_at;
use crate::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::passes::*;
#[cfg(verus_keep_ghost)]
use crate::conn::has_short;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::*;
use crate::datagram::*;
use crate::key_phase::KeyPhase;
use crate::lifecycle::Phase;
use crate::protect::*;
use crate::protect_kp::{open_next_b, past_limit, RxArgs};
use byteq::budget::Budget;
use wire::varint::VARINT_MAX;

verus! {

/// The passes over `n` bytes: each packet's opening and processing by its bytes, 21 of them at least, the two calls on the connection that a pass makes
/// besides, and one more to begin with.
pub open spec fn x_passes(n: nat) -> nat {
    0x9_0000 * n + 0x4_0000
}

/// What they ask for: a packet's opening and its list of one, and its processing (`m_c_load` for its load).
pub open spec fn m_passes(n: nat) -> nat {
    (250 + m_c_load()) * n
}

/// A datagram of `n` bytes handed over once opened: its first pass, the passes behind it, its reset tail.
pub open spec fn x_received(n: nat) -> nat {
    x_passes(n) + 2 * x_conn(0)
}

/// ... and its opening (`h3s_kp`'s `open_gen_kp`).
pub open spec fn x_opened_received(n: nat) -> nat {
    6 * x_conn(0) + x_open_datagram(n) + x_received(n)
}

pub proof fn lemma_received_cost(n: nat, end: nat, load: nat)
    requires
        load <= end <= n,
    ensures
        x_conn(load) + x_passes((n - end) as nat) + x_conn(0) <= x_received(n),
        x_received(n) == 0x9_0000 * n + 0xC_0000,
        x_opened_received(n) == 0xD_0000 * n + 0x24_0001,
        m_c_datagram(load) + m_passes((n - end) as nat) <= m_c_datagram(n) + 250 * (n - end),
{
    lemma_conn_cost_values();
    assert(m_c_load() * load + (250 + m_c_load()) * (n - end) <= m_c_load() * n + 250 * (n - end)) by (nonlinear_arith)
        requires
            m_c_load() == 0xA00,
            load <= end <= n,
    ;
}

/// One pass's costs within its bytes' share, and those of a packet that neither opens nor is in error.
pub(crate) proof fn lemma_pass_cost(n: nat, len: nat, load: nat)
    requires
        load <= len <= n,
        len >= 1,
    ensures
        x_open_work(n) + 2 <= x_passes(n) - x_conn(0),
        c_open_byte() * len + 3 + x_conn(0) + x_passes((n - len) as nat) <= x_passes(n),
        240 * len + m_passes((n - len) as nat) <= m_passes(n),
        len >= 21 ==> c_open_byte() * len + 3 + x_conn(load) + x_conn(0) + x_passes((n - len) as nat) <= x_passes(n),
        len >= 21 ==> 240 * len + 112 + m_c_load() * load + crate::ask::m_cid() + crate::ask::m_new_path() + m_passes((n - len) as nat) <= m_passes(n),
{
    lemma_conn_cost_values();
    assert(crate::path::MAX_RESPONSES == 4);
    assert(m_c_load() * load <= m_c_load() * len) by (nonlinear_arith)
        requires
            load <= len,
    ;
    assert((250 + m_c_load()) * n == (250 + m_c_load()) * (n - len) + 250 * len + m_c_load() * len) by (nonlinear_arith)
        requires
            len <= n,
    ;
}

/// A packet or an error to the connection, with room left for the CRYPTO bytes of the `left` behind it.
fn hand_on<C: ConnApi>(conn: &mut C, w: &RxArgs, packets: Vec<PlainPacket>, error: Option<(u64, PlainPacket)>, Ghost(left): Ghost<nat>, Tracked(b): Tracked<&mut Budget>)
    requires
        old(conn).wf(),
        mid_dgram(old(conn).view(), w.path, w.now),
        forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
        error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        old(b).n() >= x_conn(plains_load(plains_view(packets@))),
        v_crypto_room(old(conn).view(), plains_crypto(plains_view(packets@)) + left),
    ensures
        sized() && C::capped() ==> final(b).asked() + final(conn).mem_due() <= old(b).asked() + old(conn).mem_due() + m_c_load() * plains_load(plains_view(packets@))
            + crate::ask::m_cid() + crate::ask::m_new_path(),
        final(conn).wf(),
        handed(w.cx(), old(conn).view(), plains_view(packets@), error_view(error), final(conn).view()),
        has_short(plains_view(packets@)) || !(final(conn).view().v_phase_spec() is Open) || mid_dgram(final(conn).view(), w.path, w.now),
        v_crypto_room(final(conn).view(), left),
        old(b).n() - final(b).n() <= x_conn(plains_load(plains_view(packets@))),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(mid_dgram);
    let ghost (v0, ps, er) = (conn.view(), plains_view(packets@), error_view(error));
    proof {
        lemma_v_room_mono(v0, plains_crypto(ps) + left, plains_crypto(ps));
    }
    conn.on_more(w.path, w.d.len(), packets, error, w.now, w.rand, Tracked(b));
    proof {
        conn.lemma_wf();
        reveal(handed);
        lemma_pass_room(v0, conn.view(), w.path, w.d@.len() as usize, ps, er, w.now, w.rand@, false, left);
    }
}

/// `open_next_b`, and what the passes need of what it opened.
fn open_one<'a>(w: &RxArgs<'a>, off: usize, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Vec<PlainPacket>, Option<(u64, PlainPacket)>, usize))
    requires
        off < w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD,
        packet_at(w.d@, off as nat),
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@),
        !rx_over(opt_kp_view(*old(kp)), *old(f) as nat),
        old(b).n() >= x_open_work((w.d@.len() - off) as nat) + 2,
    ensures
        opt_kp_wf(*final(kp)),
        off < r.2 <= w.d@.len(),
        r.2 < w.d@.len() ==> *final(kp) == *old(kp) && packet_at(w.d@, r.2 as nat) && !has_short(plains_view(r.0@)),
        next_is(w.cx(), off as nat, opt_kp_view(*old(kp)), *old(f) as nat, plains_view(r.0@), error_view(r.1), opt_kp_view(*final(kp)), *final(f) as nat, r.2 as nat),
        plains_load(plains_view(r.0@)) <= r.2 - off,
        plains_crypto(plains_view(r.0@)) <= r.2 - off,
        forall|i: int| 0 <= i < r.0@.len() ==> plain_wf(#[trigger] r.0@[i]@),
        r.1 matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        r.0@.len() > 0 || r.1 is Some ==> r.2 - off >= 21,
        sized() ==> final(b).asked() <= old(b).asked() + 240 * (r.2 - off) + if r.0@.len() > 0 { 112nat } else { 0nat },
        old(b).n() - final(b).n() <= c_open_byte() * (r.2 - off) + 3,
{
    hide(rfc_unprotect_kp);
    proof {
        lemma_open_next(w.cx(), off as nat, opt_kp_view(*kp), *f as nat);
        reveal(next_is);
    }
    open_next_b(w, off, kp, f, Tracked(b))
}

/// One step of the passes: the packet at `off`, if it opens or is in error, to the connection; and where the next one begins.
fn one_pass<C: ConnApi>(conn: &mut C, w: &RxArgs, off: usize, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(b): Tracked<&mut Budget>) -> (end: usize)
    requires
        old(conn).wf(),
        old(conn).view().v_phase_spec() is Open,
        off < w.d@.len(),
        packet_at(w.d@, off as nat),
        w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD,
        mid_dgram(old(conn).view(), w.path, w.now),
        v_crypto_room(old(conn).view(), (w.d@.len() - off) as nat),
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@),
        !rx_over(opt_kp_view(*old(kp)), *old(f) as nat),
        old(b).n() >= x_passes((w.d@.len() - off) as nat) - x_conn(0),
    ensures
        off < end <= w.d@.len(),
        sized() && C::capped() ==> final(b).asked() + final(conn).mem_due() + m_passes((w.d@.len() - end) as nat) <= old(b).asked() + old(conn).mem_due() + m_passes((w.d@.len() - off) as nat),
        final(conn).wf(),
        end < w.d@.len() ==> packet_at(w.d@, end as nat) && *final(kp) == *old(kp),
        opt_kp_wf(*final(kp)),
        end == w.d@.len() || final(conn).view() == old(conn).view() || !(final(conn).view().v_phase_spec() is Open) || mid_dgram(final(conn).view(), w.path, w.now),
        v_crypto_room(final(conn).view(), (w.d@.len() - end) as nat),
        passes_on(w.cx(), old(conn).view(), off as nat, opt_kp_view(*old(kp)), *old(f) as nat, final(conn).view(), end as nat, opt_kp_view(*final(kp)), *final(f) as nat),
        old(b).n() - final(b).n() + x_conn(0) + x_passes((w.d@.len() - end) as nat) <= x_passes((w.d@.len() - off) as nat),
{
    hide(packet_at);
    hide(mid_dgram);
    hide(hp_same);
    hide(rx_over);
    hide(v_crypto_room);
    let ghost v0 = conn.view();
    let ghost (k0, f0) = (opt_kp_view(*kp), *f as nat);
    let ghost n = (w.d@.len() - off) as nat;
    proof {
        lemma_conn_cost_values();
    }
    let (packets, error, end) = open_one(w, off, kp, f, Tracked(b));
    let ghost ps = plains_view(packets@);
    let ghost er = error_view(error);
    let ghost left = (w.d@.len() - end) as nat;
    proof {
        lemma_v_room_mono(v0, n, left);
        lemma_pass_cost(n, (end - off) as nat, plains_load(ps));
    }
    if packets.len() > 0 || error.is_some() {
        proof {
            lemma_v_room_mono(v0, n, plains_crypto(ps) + left);
        }
        hand_on(conn, w, packets, error, Ghost(left), Tracked(b));
    }
    proof {
        lemma_on(w.cx(), v0, off as nat, k0, f0, ps, er, conn.view(), end as nat, opt_kp_view(*kp), *f as nat);
    }
    end
}

/// `passes` run on the connection from `from` on.
pub fn run_passes<C: ConnApi>(conn: &mut C, w: &RxArgs, from: usize, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(b): Tracked<&mut Budget>)
    requires
        old(conn).wf(),
        from <= w.d@.len(),
        from < w.d@.len() ==> w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD && packet_at(w.d@, from as nat) && (!(old(conn).view().v_phase_spec() is Open) || mid_dgram(
            old(conn).view(),
            w.path,
            w.now,
        )),
        v_crypto_room(old(conn).view(), (w.d@.len() - from) as nat),
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@),
        old(b).n() >= x_passes((w.d@.len() - from) as nat),
    ensures
        sized() && C::capped() ==> final(b).asked() + final(conn).mem_due() <= old(b).asked() + old(conn).mem_due() + m_passes((w.d@.len() - from) as nat),
        final(conn).wf(),
        opt_kp_wf(*final(kp)),
        passes(w.cx(), old(conn).view(), from as nat, opt_kp_view(*old(kp)), *old(f) as nat, final(conn).view(), opt_kp_view(*final(kp)), *final(f) as nat),
        old(b).n() - final(b).n() <= x_passes((w.d@.len() - from) as nat),
{
    hide(passes);
    hide(rx_over);
    hide(hp_same);
    hide(packet_at);
    hide(mid_dgram);
    let ghost v0 = conn.view();
    let ghost (k0, f0) = (opt_kp_view(*kp), *f as nat);
    let ghost cx = w.cx();
    let mut off = from;
    proof {
        lemma_conn_cost_values();
        lemma_leads_start(cx, v0, off as nat, k0, f0);
    }
    while off < w.d.len()
        invariant_except_break
            old(b).n() - b.n() + x_passes((w.d@.len() - off) as nat) <= x_passes((w.d@.len() - from) as nat),
        invariant
            from <= off <= w.d@.len(),
            conn.wf(),
            off < w.d@.len() ==> w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD && packet_at(w.d@, off as nat) && *kp == *old(kp) && (!(conn.view().v_phase_spec() is Open)
                || mid_dgram(conn.view(), w.path, w.now)),
            v_crypto_room(conn.view(), (w.d@.len() - off) as nat),
            opt_kp_wf(*kp),
            opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@),
            cx == w.cx(),
            leads(cx, v0, from as nat, k0, f0, conn.view(), off as nat, opt_kp_view(*kp), *f as nat),
            sized() && C::capped() ==> b.asked() + conn.mem_due() + m_passes((w.d@.len() - off) as nat) <= old(b).asked() + old(conn).mem_due() + m_passes(
                (w.d@.len() - from) as nat,
            ),
            old(b).n() >= x_passes((w.d@.len() - from) as nat),
        ensures
            old(b).n() - b.n() <= x_passes((w.d@.len() - from) as nat),
            !pass_due(cx, conn.view(), off as nat, opt_kp_view(*kp), *f as nat),
        decreases w.d@.len() - off,
    {
        proof {
            lemma_conn_cost_values();
        }
        let ph = conn.phase(Tracked(b));
        if !matches!(ph, Phase::Open) || past_limit(kp, *f) {
            break;
        }
        let ghost (v, k, g) = (conn.view(), opt_kp_view(*kp), *f as nat);
        let end = one_pass(conn, w, off, kp, f, Tracked(b));
        proof {
            lemma_leads_on(cx, v0, from as nat, k0, f0, v, off as nat, k, g, conn.view(), end as nat, opt_kp_view(*kp), *f as nat);
        }
        off = end;
    }
    proof {
        lemma_leads_end(cx, v0, from as nat, k0, f0, conn.view(), off as nat, opt_kp_view(*kp), *f as nat);
    }
}

} // verus!
