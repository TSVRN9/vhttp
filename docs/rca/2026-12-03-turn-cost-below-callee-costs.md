# RCA: the turn's cost bound sits below the costs of the calls it makes (scaffold SC-3 / SC-1a)

Status: fixed by Task 23 (phase-sc-t23): the turn's constants raised under the coordinator's ruling (b) and further
to cover the nested layers, caught by `lemma_turn_cost` (since replaced by `shell::units_g::costs::lemma_unit_covers`,
which the units' own cost proofs call) and `lemma_mem_sum`; the same shape one and two
layers down is docs/rca/2026-12-03-layer-constants-below-callees.md.

- **Defect.** `shell::theorem::x_turn` (Task 19, `dd3d9fb`) charges `c_turn_byte() = 4096` units per received or sent
  byte and `c_turn_unit() = 2^20` per unit. A turn's datagram unit reaches `Connection::on_datagram`, whose proved cost
  today is `c_dgram(load) = (c_unit() + 4) · load + 27` with `c_unit() = 200,000` (quic `conn::c_unit`, 9b2 Task 10d):
  about 200,004 units per byte of the datagram's load, 49 times the turn's per-byte allowance. The TLS and h3 calls of
  the same unit add their own per-byte costs. So T8's `lemma_turn_cost` (Task 23) cannot be proved over any
  `ConnApi` contract that today's `Connection` can meet. `ConnApi`'s constants (Task 20, `quic::api::cost`:
  `c_conn_byte = 2^18`, `c_conn_call = 2^18`) are set at today's proved costs with headroom, so the gap is now explicit
  at the trait boundary. The memory side had the same shape: `shell::theorem::mem_conn` (2 MiB per slot) is the whole
  slot, and Task 20's first draft gave the connection alone that much (`conn_mem_cap`). That draft value was lowered to
  1.5 MiB before commit; TLS and h3 share the rest.
- **Escape.** The turn's constants were written before the traits whose calls the turn makes existed, and nothing
  related the two: `x_turn` is an open spec fn over closed constants, and no lemma yet composes the callees' `x_*`
  into it. Constants "set with headroom" (§7.5) were checked against nothing.
- **Class.** New: C23, *a cost or memory bound set without a proof against the bounds of what it calls or contains*
  (a contract constant that does not compose).
- **Catch.** A proof obligation, written with the contract that sums the others: Task 23's `lemma_turn_cost` must
  prove `x_turn(d_in, d_out, n) >= Σ` the `x_*` of the calls a turn makes (`x_conn`, `x_route_op`, `x_rec`, the TLS and
  h3 `x_*`), and `lemma_mem_sum` must prove `conn_mem_cap() + tls + h3 <= mem_conn()`. Until those lemmas exist, every
  trait task records in its report the inequality its constants must meet against the layer above. The fix of the
  instance is Task 23's: raise `c_turn_byte` (to at least the sum of the per-byte constants of quic, tls and h3) and
  `c_turn_unit` by ruling (§7.5), or lower the callees' constants where a fill proves less.
- **Evidence.** `c_unit() = 200,000` (crates/quic/src/conn/mod.rs, `c_unit`) against `c_turn_byte() = 4096`
  (crates/shell/src/theorem.rs); `c_conn_byte()` and `conn_mem_cap()` in crates/quic/src/api/cost.rs.
