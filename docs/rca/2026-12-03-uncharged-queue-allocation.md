# Uncharged queue allocation in SendStream::write

Defect: `SendStream::write` made its `ByteQueue` (`2·cap` zero-filled bytes, cost `2·cap + 1` by ruling R8) on the first
write to an empty stream, and neither its ghost cost (it returned none) nor any ensures counted it. Escape: `write` had no
cost carrier, so cost-charge had nothing to key on, and the queue constructor's cost is charged "at the caller" by
convention only. Class: uncharged allocation. Closed in the budget form: `write_b` ticks `2·cap + 1` at the allocation and
its bound includes it, so the budget (checked by Verus and ctmir) sees it. The old `write` stays until its callers convert.
