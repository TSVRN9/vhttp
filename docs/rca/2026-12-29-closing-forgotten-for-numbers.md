# A closing connection was forgotten when its close could not be numbered

## What happened
`tx_close::build_close` ran `close_unnumbered` when a space in use could number no packet more (RFC 9000 §12.3, §17.1): the connection
became Closed at once, and its state went before the closing period that the client had been given ran out. Packets of the client's in
that time met no connection.

## Why
§12.3 says to close "without sending a CONNECTION_CLOSE frame or any further packets". That was read as "discard the state". A closing
connection is already closed; §10.2 asks that its state persist for three PTOs.

## Fix
The closing branch sends nothing and stays Closing until its period ends. `v_close_out` (a closing poll sends unless §8.1 holds it) says
the second case, no number left (`v_pn_dry`). `conn_tx_ended`: a poll closes for good only an open connection.
`quictls::ends::call_over` says it of every call (`lemma_over_dry_rejects`), so `gone::kept_till` needs no escape for numbers.

## Class
A silent close taken from Closing or Draining cuts a period the peer relies on. `call_over` now states, for every call, that a
connection that is not open closes for good only by its timer or by a packet that retires the last connection ID.

## How it was found
Proving that nothing excuses a dropped state once many packets were sent (cl-gone2-dry-count): the acts could not say the numbers were
used up, because an acknowledgement behind the frame that closed the connection is never read.
