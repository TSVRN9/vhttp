//! `master::peak_ok` refuses a turn that asks the allocator for more than its cap, and a turn left out of the measurements.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// A turn that asked for more than `m_turn` of the bytes it took in and the datagrams it sent.
pub proof fn lemma_dear_turn_rejects(h: Seq<Ev>, asked: Seq<nat>, i: int)
    requires
        0 <= i < asked.len(),
        asked[i] > m_turn(recv_bytes(turn_of(h, i)), dgrams_out(turn_of(h, i))),
    ensures
        !peak_ok(h, asked),
{
    reveal(peak_ok);
}

/// The same turn, of the whole statement: no account of the connections makes up for it.
pub proof fn lemma_dear_turn_in_master_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res, i: int)
    requires
        0 <= i < r.asked.len(),
        r.asked[i] > TURN_MEM(),
    ensures
        !master(h, cfg, ls, r),
{
    if master(h, cfg, ls, r) {
        assert(peak_ok(h, r.asked));
        lemma_dear_at_any_size_rejects(h, r.asked, i);
    }
}

/// A start that held more than `BOOT_MEM` at some moment: no account of the connections, and no turn, makes up for it.
pub proof fn lemma_dear_boot_in_master_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        r.boot > BOOT_MEM(),
    ensures
        !master(h, cfg, ls, r),
{
}

/// MM-166 (fixed): a server that counts the bytes of more connections than live, so of one that is over at least, however few.
pub proof fn lemma_bytes_of_the_dead_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        r.conns.len() > 0,
        forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]).acts.last() is Gone,
    ensures
        !master(h, cfg, ls, r),
{
    assert(not_over(ls) =~= Set::empty());
}

/// A turn that asked for more than `TURN_MEM`, however much it took in or sent: no history excuses it.
pub proof fn lemma_dear_at_any_size_rejects(h: Seq<Ev>, asked: Seq<nat>, i: int)
    requires
        0 <= i < asked.len(),
        asked[i] > TURN_MEM(),
    ensures
        !peak_ok(h, asked),
{
    reveal(peak_ok);
}

/// A turn whose requests are not among the measurements, or one too many.
pub proof fn lemma_unmeasured_turn_rejects(h: Seq<Ev>, asked: Seq<nat>)
    requires
        asked.len() != clocks(h).len(),
    ensures
        !peak_ok(h, asked),
{
    reveal(peak_ok);
}

/// One turn that takes in nothing and sends nothing: within its cap it is accepted, one byte more is refused, and so is saying
/// nothing of it. So the premises above are met.
pub proof fn lemma_quiet_turn_dearer_rejects(cfg: SpecConfig, bytes: Seq<u8>)
    ensures
        ({
            let h = seq![Ev::Start { cfg }, Ev::Clock { read: 1, now: 1, slept: None }, Ev::Rand { bytes }];
            &&& peak_ok(h, seq![m_turn(0, 0)])
            &&& !peak_ok(h, seq![m_turn(0, 0) + 1])
            &&& !peak_ok(h, Seq::empty())
        }),
{
    reveal(peak_ok);
    let (a, c, r) = (Ev::Start { cfg }, Ev::Clock { read: 1, now: 1, slept: None }, Ev::Rand { bytes });
    let h = seq![a, c, r];
    assert(h.drop_last() =~= seq![a, c]);
    assert(seq![a, c].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Ev>::empty());
    reveal_with_fuel(clocks, 4);
    assert(clocks(h) =~= seq![1int]);
    let t = turn_of(h, 0);
    assert(t =~= seq![c, r]);
    assert(t.drop_last() =~= seq![c]);
    assert(seq![c].drop_last() =~= Seq::<Ev>::empty());
    reveal_with_fuel(recv_bytes, 3);
    reveal_with_fuel(dgrams_out, 3);
    lemma_turn_mem(0, 0);
    assert(seq![m_turn(0, 0) + 1][0] > m_turn(recv_bytes(t), dgrams_out(t)));
}

} // verus!
