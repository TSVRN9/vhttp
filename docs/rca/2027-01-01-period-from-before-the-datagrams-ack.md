# The statement measured a closing period at a packet that had more behind it

## What was wrong

`master::gone_ok` lets the state of a connection go three PTOs after the first act that ends it (`end_at`), with the PTO as the acts up
to there left it. A datagram's first packet can be that act while the server is not through: it reads all packets of the datagram before
it lets TLS see what came, and RFC 9001 §4.1.3's check of a CRYPTO byte at a superseded level is part of TLS's step. An ACK frame in a
later packet of the datagram then gives the round trip a sample before the server closes, and its three PTOs are shorter than the
statement's. With one Initial packet of the server's unacknowledged: 975 ms instead of 3072 ms
(crates/quictls/tests/server_g.rs, `an_ack_behind_a_superseded_byte_shortens_the_period`).

The server is right. RFC 9000 §10.2: "These states SHOULD persist for at least three times the current PTO interval". It enters the
closing state after the datagram, and the PTO current then is the one that has the ACK. §12.2 has it process each coalesced packet.

Others close earlier, at the packet in error, and so never meet this: quiche returns from `recv` at the TLS error and sets the timer when
it writes the close; quinn sets the timer in the packet that fails and ignores the ACK of a later one; ngtcp2 stops reading the datagram
(read from their sources, not run). For none of them does the later ACK enter the period.

## Mend

`gone_ok` has one more ground (`datagram_period_over`): the connection was not ending before a datagram, was by some act before the last
packet it took of it, and three PTOs as that last packet left them are over, from its time. It only widens `gone_ok`, which was refusing a
lawful server; the premise `acts_allowed` was true of such a run by `gone_excused`.

Witnesses: `critic::ended::lemma_end_before_the_datagrams_ack_rejects` (the old rule) and `lemma_end_in_no_datagram_rejects` (the near
case: packets that came in later datagrams give no shorter period).

## The class

A period read "as of the packet" where the server reads it "as of the datagram". The mirror case was mm-may-close-settled and
docs/rca/2026-12-31-period-from-an-ack-never-taken.md: an ACK behind the frame in error, never taken. For each moment the statement
names, ask which of the two the server's step runs at.

## Not looked at

`due_at` of an ending connection is `end_at` with the longest PTOs at the same act. An ACK in a later packet that RAISES the PTO makes the
server's period longer than that. Neither tested nor proved either way here.
