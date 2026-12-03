# ACK and loss workers of a sending part left out of `Streams::on_frame_acked` and `on_frame_lost`

Defect: `Streams::send_op` called `SendStream::on_data_acked` and `on_data_lost`, whose work is `c_ss1() * (h + 1) +
c_ss2() * MAX_FLUSH` (D10 (e)). Those two returned nothing (the `_w` forms return the cost, the wrappers drop it), so the
cost ensures of `send_op`, `on_frame_acked` and `on_frame_lost` (`(old.n_entries - new.n_entries) * c_gc()`, and none
for a loss) counted only `gc`. Escape: cost-charge keys on fns that return a `Ghost<nat>`, and a unit-returning wrapper
that drops its callee's cost has none, so no gate saw the dropped term. Class: a cost dropped by a wrapper
(`sc-budget-unticked`, the same class as the uncharged queue allocation). Closed in the budget forms: `send_op_at_b` calls
`on_data_acked_b`/`on_data_lost_b`, whose `requires` the callers' budgets must now cover, so `send_op_b`,
`on_frame_acked_b` and `on_frame_lost_b` state `entry_ack_cost` (`send_op_cost`, `ack_send_cost`) in their bounds, and a
twin that dropped it fails Verus. The old fns stay until conn converts.
