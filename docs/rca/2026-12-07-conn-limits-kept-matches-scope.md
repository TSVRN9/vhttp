# `conn_limits_kept` required streams in the old state: a chained `matches` scoped over `==>` (phase sc, QS-4b)

Status: fixed on phase-sc-qs4b (d4cd3349).

- **Defect**:
  - QS-4's `conn_limits_kept(old, new)` (crates/quic/src/conn/stream_count.rs) read
    `old.streams.streams matches Some(s0) && new.streams.streams matches Some(s1) ==> peer_limits_kept(s0, s1)`.
  - Verus scopes the second `matches` over the `==>`. The text means `old has streams && (new has streams ==> ..)`, not
    `(both have streams) ==> ..`. So the relation was false whenever `old` had no streams: before `on_peer_params`, and
    after a close.
  - Checked on the pinned Verus with a two-line spec: `a matches Some(x) && b matches Some(y) ==> x <= y` fails at
    `(None, None)`.
  - Consequence: `lemma_conn_peer_step_trans` required `conn_limits_kept(a, b)`. With `a.streams` None that requirement
    was unsatisfiable, so the lemma's `None` arms were proved vacuously. The fix exposed that one of those arms is false:
    `None -> Some` (with events) then `Some -> None` is not a `None -> None` step, which appends nothing. The lemma now
    requires `a.streams None && b.streams Some ==> c.streams Some`.
  - Fix: `conn_limits_kept` is a `match` on the pair (`(Some(s0), Some(s1)) => peer_limits_kept(s0, s1), _ => true`).
- **Escape**:
  - No lemma instantiated the relation at a state without streams, and no op ensured it yet (QS-4 left the ConnApi
    ensures as proposals). The vacuous trans arm verified.
  - A single `matches` followed by `&& .. ==>` does mean `(matches && ..) ==> ..` (conn/mod.rs `stream_write_ensures`'
    flush clause relies on it and verifies with `Err` results), so the reading looked familiar. The two-`matches` form
    is what differs.
- **Class**: C25 (unimplementable contract: a spec stronger than intended). This instance: a relation unsatisfiable at a reachable state, which
  makes the lemmas that assume it vacuous there.
- **Catch** (proof obligation):
  - Each step relation QS-4b adds or ensures has a witness at every view, with or without streams.
    `lemma_conn_peer_step_same` and `lemma_conn_peer_step_close` prove `conn_peer_step(v, v')` and
    `conn_limits_kept(v, v')` for any `conn_peer_inv` view, including `streams None`.
  - The pub fns `close`, `on_peer_params`, `stream_write_b`, `stream_reset_b`, `stream_stop_sending` and
    `backlog_step_b` now ensure both relations on every path. So any relation unsatisfiable at a reachable state fails
    those proofs.
  - `sat_ConnApi`'s witness carries every `conn_step_<op>`, the new conjuncts included, at a view without streams.
- **Evidence**:
  - With the old text, `lemma_conn_peer_step_same` and `lemma_conn_peer_step_close` failed on `conn_limits_kept`
    (stream_count.rs:262, :280, the first run after adding them).
  - With the fix, `lemma_conn_peer_step_trans` failed until the missing requires was added.
