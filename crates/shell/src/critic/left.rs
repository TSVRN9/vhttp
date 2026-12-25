//! What clause E2's run-level halves refuse (`used::used_told`, `used::queued_told`, `no_reply_lost::replies_told`; `story::accounted_by`
//! has the three): a server that waits and has forgotten a request, a byte or an end the client sent, or a message TLS gave it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::h3_run::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::no_reply_lost::*;
use crate::theorem::*;
use crate::used::*;
use quic::payload::PacketKind;
use quic::route::ConnId;
use tls::flight::Level;

verus! {

/// The server waited at unit `k` with connection `c` open.
pub open spec fn waited(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& 0 <= k < units.len() && slept_at(units, k) is Some
    &&& run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
}

/// The life that `c` leads at view `k`.
pub open spec fn led_life(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> Life {
    let w = led_of(run, units, k).0;
    w.ls[w.who[c]]
}

/// It waited, and the request on stream `id` had no response, was not cut off, and had no earlier output to wait for.
pub proof fn lemma_forgotten_request_rejects(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, id: u64)
    requires
        waited(run, units, k, c),
        ({
            let (l, q) = (led_life(run, units, k, c), run[k].slots[c].q);
            &&& owed_reply(run[k].hist, cfg, l.acts, id) is Some && !answered(run[k].hist, cfg, l, l.acts, id)
            &&& !cut_off(q, id) && q.h3s.pending.len() == 0
        }),
    ensures
        !replies_told(cfg, run, units),
{
    reveal(replies_told);
    reveal(replies_at);
    reveal(replies_kept);
    let (l, q) = (led_life(run, units, k, c), run[k].slots[c].q);
    assert(!reply_kept(run[k].hist, cfg, l, q, id));
}

/// It waited, and byte `n` of stream `id` was there in order, unread, and no end read before it.
pub proof fn lemma_unread_byte_rejects(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, id: u64, n: nat)
    requires
        waited(run, units, k, c),
        ({
            let l = led_life(run, units, k, c);
            &&& owes(run[k].hist, cfg, l, l.acts, slept_at(units, k)->0, Duty::Read(id, n)) && !h3_read(l.acts, id).1
        }),
    ensures
        !used_told(cfg, run, units),
{
    hide(owes);
    reveal(used_told);
    reveal(used_at);
    reveal(none_unused);
}

/// It waited, and the end of stream `id` was there, unread.
pub proof fn lemma_unread_end_rejects(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, id: u64)
    requires
        waited(run, units, k, c),
        ({
            let l = led_life(run, units, k, c);
            owes(run[k].hist, cfg, l, l.acts, slept_at(units, k)->0, Duty::Fin(id))
        }),
    ensures
        !used_told(cfg, run, units),
{
    hide(owes);
    reveal(used_told);
    reveal(used_at);
    reveal(none_unused);
}

/// It waited, and byte `n` of level `lv`'s CRYPTO stream was there in order, not given to TLS.
pub proof fn lemma_ungiven_byte_rejects(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, lv: Level, n: nat)
    requires
        waited(run, units, k, c),
        ({
            let l = led_life(run, units, k, c);
            owes(run[k].hist, cfg, l, l.acts, slept_at(units, k)->0, Duty::Tls(lv, n))
        }),
    ensures
        !used_told(cfg, run, units),
{
    hide(owes);
    reveal(used_told);
    reveal(used_at);
    reveal(none_unused);
}

/// It waited, and the CRYPTO stream of a level it still has lacked some of what TLS said there.
pub proof fn lemma_unsaid_message_rejects(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, lv: PacketKind)
    requires
        waited(run, units, k, c),
        !(lv is OneRtt),
        ({
            let (l, x) = (led_life(run, units, k, c), run[k].slots[c].q.h3s.conn);
            &&& x.v_live(lv)
            &&& x.v_crypto_written_spec(lv).len() < tls_messages(tls(run[k].hist, cfg, l, l.acts).1, level_of(lv)).len()
        }),
    ensures
        !queued_told(cfg, run, units),
{
    reveal(queued_told);
    reveal(queued_at);
}

} // verus!
