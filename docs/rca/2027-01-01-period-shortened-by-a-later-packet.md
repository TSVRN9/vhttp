# A later packet of the ending datagram shortened the closing period

## What happened

TLS runs once all packets of a datagram are taken, so a connection it closes for the datagram's CRYPTO bytes took its probe timeout after
whatever ACK came behind them. In `quictls` `an_ack_behind_a_superseded_byte_does_not_shorten_the_period` the closing period was 975 ms with an
ACK in the second packet against 3072 ms without it. `master::gone_ok` counts three PTOs from the packet that ended the connection, so the server
could drop the state before the time the statement asks.

## Why

The close read one value, the probe timeout of the moment, as if the moment of deciding were the moment the connection ended. For a close made
inside a packet they are the same; for one made after the datagram (TLS's refusals, HTTP/3's, the AEAD's limits) they are not, and nothing held
what the PTO had been. RFC 9000 §10.2 asks for at least three times the PTO, so a longer period is always lawful and a shorter one is what has to
be ruled out. quiche, quinn and ngtcp2 keep the period by the PTO where the connection ended (read from their sources, not run).

## Why it was not caught

No test closed from TLS's step with an ACK behind the violation, and `gone_excused` held this shape, so no proof asked it.

## The fix, and what closes the class

Every ACK taken notes the probe timeout it began from (`Connection::note_pto`), the longest of a datagram's being kept; every close goes through
`close_body`, which takes the longer of that and the current one when the datagram is this call's. So no close of this call's datagram, whatever
decides it, is kept shorter than any PTO the datagram had before an ACK. The draining period of a peer's CONNECTION_CLOSE or a stateless reset
is set where it is seen and does not move after.

## Not looked at

`due_at` of an ending connection takes `end_at` with the longest PTOs at the same act: an ACK in a later packet that raises the PTO makes the
server's period longer than that. Neither tested nor proved. The stronger bound the server now keeps is not in an ensures of `quic` (`ended_in`
says three times the current PTO): a proof that wants it has to add it.
