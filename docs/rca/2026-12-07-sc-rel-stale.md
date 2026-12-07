# sc_rel's generated relations drifted from their sources (found 2026-12-07 by CONN-IF)

- **Defect**:
  - `tools/sc_rel.py` writes four relation files from exec fns' `ensures`:
    - `crates/h3/src/api_spec/h3_step.rs` and `h3_vocab.rs`;
    - `crates/quic/src/api_spec/h3s_ensures.rs`;
    - `crates/quictls/src/api_spec/qs_ensures.rs`.
  - No gate runs its `--check`, and it no longer runs at all:
    - three configs name files the module splits removed (`crates/h3/src/conn.rs`, `crates/quictls/src/server.rs`);
    - h3's `H3Conn` methods now take their ensures from `H3Api`;
    - quictls's ensures are `Self::*_ensures` relations, which the generator copies as text it cannot expand.
  - Every fill since has hand-edited the four files (CONN-IF-H3 ruling CIFH-R4 is one).
- **Wrong spec this let through**: `qs_ensures_feed`, which `QuicServerApi::receive`'s relation composes (qs_step.rs,
  compose.rs).
  - It lacks QT-2's clauses on `QuicServer::feed`:
    - a TLS-feed refusal closes with a code `feed_allowed_err` names, on its witness (the server after the read and
      the bytes read);
    - `ok` keeps an open connection open.
  - `QuicServer::feed` ensures both. The interface states less than the implementation proves: an error path of
    `receive` has no acceptance clause at the API (CLAUDE.local B5).
  - `h3s_ensures_pump` lacks `budgeted() ==` against the old `H3Server::pump`. That is weaker, not wrong.
  - The other drifts are the intended R5 edits (`h3s_resp_over`, `one_response_f`).
- **Escape**: `sc_rel --check` was a manual step, unlike `sc_conn_view --check` (cheapgates). When the module splits
  moved its sources, the generator failed closed for anyone who ran it, but nobody ran it, so hand edits replaced it.
- **Class**: C4 (gate fail-open: a generated file with no check in the gate set).
- **Catch**:
  - Open, carryover `sc-rel-stale`: rebuild sc_rel on `*_ensures` relation bodies (as sc_conn_view reads
    `Connection::<op>_ensures`) with module directories as sources, regenerate the four files, and wire `--check`
    into cheapgates and quick.sh.
  - The `qs_ensures_feed` gap is carryover `sc-qs-feed-acc`, for QuicServerApi's owner: state the feed acceptance
    clause in the receive relation.
