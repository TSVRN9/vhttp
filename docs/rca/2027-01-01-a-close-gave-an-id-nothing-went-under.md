# A silent close gave the active path an ID that nothing went under

## What was wrong

A connection left with no usable connection ID closes silently (RFC 9000 §5.1.2, §9.5). On the way out, `strand_active` gave the active
path the client's current ID, which another path held, took it from that path (`repair_pairs`, §9.5), and sent nothing more. The state
then said that the active path had an ID that had never gone to its address, and that the path it had gone to had none.

No datagram was wrong: a closed connection sends nothing. The state was, and the proofs that tie the server's record of the client's IDs
to what it sent could not be stated of it: `conn_stranded` had to leave the active path out of "every path's ID is in its record", and
the rest of the argument would have needed an invariant about paths that once sent the current ID.

## Why

The function kept the full connection's rule "the active path has a live ID" across the close. `wf_dcids` asked it of every connection,
so the cheapest way to close with a well-formed state was to give the path the one live ID there was. The rule has a purpose only while
something may be sent.

## Fix

`strand_active` closes and moves no ID. `wf_dcids` lets a closed connection's active path keep the retired ID, as it already did for the
mark of a stranding not yet decided. At the packet's end, `settle_active` first takes the current ID for the active path if no other
path holds it under another of ours (`take_current`, as `rewrite_active` does), and the connection stays open; it closes only when another
path holds it. So the ID stays with a path it went out under, and of a stranded close every path's ID is in its record (`all_recorded`).

## The class

A step that ends a connection edits state only to keep an invariant. Such an edit claims something that did not happen. The invariant
should be weakened to the states in which it means something (`closed ||`), not satisfied by an edit.

Test: `crates/quic/tests/stranded.rs`, `a_silent_close_moves_no_id` (the run ends with the same phase and sends nothing either way; the
paths' IDs differ).
