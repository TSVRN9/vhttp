//! Per-stream state.
use super::*;

verus! {

// =============================================================================
// Per-stream state
// =============================================================================

pub(super) struct ReqEntry {
    pub(super) id: u64,
    pub(super) stream: RequestStream,
    /// Request bytes are still processed: no FIN, error or internal answer yet.
    pub(super) rx_open: bool,
    /// The peer's sending part has ended (FIN seen).
    pub(super) fin_seen: bool,
    /// The request head was delivered to the application.
    pub(super) head: bool,
    /// The delivered request's method is HEAD (its response carries no content).
    pub(super) is_head: bool,
    /// Our sending part is open: no response, reset, or peer STOP_SENDING yet.
    pub(super) send_open: bool,
    /// A trailer section received, held until the request ends.
    pub(super) trailers: Vec<FieldLine>,
}

pub(super) open spec fn req_entry_ok(e: ReqEntry) -> bool {
    &&& e.id % 4 == 0
    &&& e.stream.wf()
    &&& e.rx_open ==> !e.stream.done() && !e.fin_seen
}

pub(super) open spec fn req_hist_of(e: ReqEntry) -> (Seq<u8>, Seq<SpecReqEvent>, Fields) {
    (e.stream.all(), e.stream.emitted(), fields_view(e.trailers@))
}

pub(super) struct UniEntry {
    pub(super) id: u64,
    pub(super) stream: UniStream,
}

pub(super) open spec fn uni_hist_of(e: UniEntry) -> (Seq<u8>, SeenUni, Seq<SpecUniEvent>) {
    (e.stream.all(), e.stream.seen_before(), e.stream.emitted())
}

/// A request stream's state as `req_state` reports it.
pub struct ReqState {
    /// Request bytes are still processed: no FIN, error or internal answer yet.
    pub receiving: bool,
    /// The request head was delivered to the application.
    pub head: bool,
    /// Our sending part is open.
    pub send_open: bool,
    /// The peer's sending part has ended (FIN seen).
    pub fin_seen: bool,
    /// The delivered request's method is HEAD.
    pub is_head: bool,
}

pub(super) open spec fn state_of(e: ReqEntry) -> ReqState {
    ReqState {
        receiving: e.rx_open,
        head: e.head,
        send_open: e.send_open,
        fin_seen: e.fin_seen,
        is_head: e.is_head,
    }
}

pub(super) type RHist = (Seq<u8>, Seq<SpecReqEvent>, Fields);

pub(super) type UHist = (Seq<u8>, SeenUni, Seq<SpecUniEvent>);

/// The request table's view: each entry under its own ID, valid, with its history in `h`.
#[verifier::opaque]
pub(super) open spec fn reqs_ok(m: Map<u64, Box<ReqEntry>>, h: Map<u64, RHist>) -> bool {
    forall|id: u64|
        #[trigger] m.contains_key(id) ==> m[id].id == id && req_entry_ok(*m[id]) && h.contains_key(id) && h[id]
            == req_hist_of(*m[id])
}

/// The uni table's view: each entry under its own ID (a client uni stream), live, with its history in `h`.
#[verifier::opaque]
pub(super) open spec fn unis_ok(m: Map<u64, Box<UniEntry>>, h: Map<u64, UHist>) -> bool {
    forall|id: u64|
        #[trigger] m.contains_key(id) ==> m[id].id == id && id % 4 == 2 && m[id].stream.wf() && !m[id].stream.done()
            && h.contains_key(id) && h[id] == uni_hist_of(*m[id])
}

/// `st` mirrors the request table: its keys, each with its entry's state.
#[verifier::opaque]
pub(super) open spec fn req_dom(m: Map<u64, Box<ReqEntry>>, st: Map<u64, ReqState>) -> bool {
    &&& st.dom() == m.dom()
    &&& forall|id: u64| #[trigger] st.contains_key(id) ==> st[id] == state_of(*m[id])
}

/// `us` is the uni table's key set.
#[verifier::opaque]
pub(super) open spec fn uni_dom(m: Map<u64, Box<UniEntry>>, us: Set<u64>) -> bool {
    us == m.dom()
}

/// Putting `k` back after taking it out is setting it.
pub(super) proof fn lemma_map_put<K, V>(m: Map<K, V>, k: K, v: V)
    ensures
        m.remove(k).insert(k, v) == m.insert(k, v),
{
    assert(m.remove(k).insert(k, v) =~= m.insert(k, v));
}

/// Removing an absent key changes nothing.
pub(super) proof fn lemma_map_absent<K, V>(m: Map<K, V>, k: K)
    ensures
        !m.contains_key(k) ==> m.remove(k) == m,
{
    if !m.contains_key(k) {
        assert(m.remove(k) =~= m);
    }
}

/// A request table lookup: the entry, its state and its history, or neither entry nor state.
pub(super) proof fn lemma_req_get(m: Map<u64, Box<ReqEntry>>, h: Map<u64, RHist>, st: Map<u64, ReqState>, id: u64)
    requires
        reqs_ok(m, h),
        req_dom(m, st),
    ensures
        st.contains_key(id) == m.contains_key(id),
        m.contains_key(id) ==> m[id].id == id && req_entry_ok(*m[id]) && h.contains_key(id) && h[id]
            == req_hist_of(*m[id]) && st[id] == state_of(*m[id]),
{
    reveal(reqs_ok);
    reveal(req_dom);
    assert(st.dom().contains(id) == m.dom().contains(id));
}

/// Setting a request entry keeps the view's invariant, with its history and state set.
pub(super) proof fn lemma_req_set(m: Map<u64, Box<ReqEntry>>, h: Map<u64, RHist>, st: Map<u64, ReqState>, e: Box<ReqEntry>)
    requires
        reqs_ok(m, h),
        req_dom(m, st),
        req_entry_ok(*e),
    ensures
        reqs_ok(m.insert(e.id, e), h.insert(e.id, req_hist_of(*e))),
        req_dom(m.insert(e.id, e), st.insert(e.id, state_of(*e))),
{
    reveal(reqs_ok);
    reveal(req_dom);
    assert(st.insert(e.id, state_of(*e)).dom() =~= m.insert(e.id, e).dom());
}

/// Removing request entry `id` keeps the view's invariant, under any history `h2` that agrees off `id`.
pub(super) proof fn lemma_req_del(
    m: Map<u64, Box<ReqEntry>>,
    h: Map<u64, RHist>,
    h2: Map<u64, RHist>,
    st: Map<u64, ReqState>,
    id: u64,
)
    requires
        reqs_ok(m, h),
        req_dom(m, st),
        forall|x: u64|
            #![trigger h2.contains_key(x)]
            #![trigger h2[x]]
            x != id && h.contains_key(x) ==> h2.contains_key(x) && h2[x] == h[x],
    ensures
        reqs_ok(m.remove(id), h2),
        req_dom(m.remove(id), st.remove(id)),
{
    reveal(reqs_ok);
    reveal(req_dom);
    assert(st.remove(id).dom() =~= m.remove(id).dom());
}

/// A uni table lookup: the entry and its history, or no entry.
pub(super) proof fn lemma_uni_get(m: Map<u64, Box<UniEntry>>, h: Map<u64, UHist>, us: Set<u64>, id: u64)
    requires
        unis_ok(m, h),
        uni_dom(m, us),
    ensures
        us.contains(id) == m.contains_key(id),
        m.contains_key(id) ==> m[id].id == id && id % 4 == 2 && m[id].stream.wf() && !m[id].stream.done()
            && h.contains_key(id) && h[id] == uni_hist_of(*m[id]),
{
    reveal(unis_ok);
    reveal(uni_dom);
}

/// Setting a uni entry keeps the view's invariant, with its history set and its ID tracked.
pub(super) proof fn lemma_uni_set(m: Map<u64, Box<UniEntry>>, h: Map<u64, UHist>, us: Set<u64>, e: Box<UniEntry>)
    requires
        unis_ok(m, h),
        uni_dom(m, us),
        e.id % 4 == 2,
        e.stream.wf(),
        !e.stream.done(),
    ensures
        unis_ok(m.insert(e.id, e), h.insert(e.id, uni_hist_of(*e))),
        uni_dom(m.insert(e.id, e), us.insert(e.id)),
{
    reveal(unis_ok);
    reveal(uni_dom);
    assert(us.insert(e.id) =~= m.insert(e.id, e).dom());
}

/// Removing uni entry `id` keeps the view's invariant, under any history `h2` that agrees off `id`.
pub(super) proof fn lemma_uni_del(m: Map<u64, Box<UniEntry>>, h: Map<u64, UHist>, h2: Map<u64, UHist>, us: Set<u64>, id: u64)
    requires
        unis_ok(m, h),
        uni_dom(m, us),
        forall|x: u64|
            #![trigger h2.contains_key(x)]
            #![trigger h2[x]]
            x != id && h.contains_key(x) ==> h2.contains_key(x) && h2[x] == h[x],
    ensures
        unis_ok(m.remove(id), h2),
        uni_dom(m.remove(id), us.remove(id)),
{
    reveal(unis_ok);
    reveal(uni_dom);
    assert(us.remove(id) =~= m.remove(id).dom());
}

/// The buffers a dropped request entry frees beside its box: its queue's (at most two), its trailer list and each
/// trailer line's two.
pub(super) open spec fn req_frees(e: ReqEntry) -> nat {
    3 + 2 * e.trailers@.len()
}

/// The buffers a dropped uni entry frees beside its box: its queue's (at most two).
pub(super) open spec fn uni_frees() -> nat {
    2
}


} // verus!
