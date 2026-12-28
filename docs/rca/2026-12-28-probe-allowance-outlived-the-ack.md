# A probe timeout's allowance outlived the acknowledgment (MM-198, cl-holerec, 2026-12-28)

- **Defect.** `master::probes` counts the datagrams that a PTO lets past the congestion window: 2 at a `Pto` act, one less for each datagram that can be a probe. Nothing else lowered it. A server whose timeout expired, that
  sent one probe and had it acknowledged, kept the second datagram for ever: any ack-eliciting datagram, at any later time, could go past the window and past the burst limit (`burst` leaves out what `probes` covers). RFC 9002 §7 has the
  exception only for a packet "sent on a PTO timer expiration".
- **Root cause.** A permission was modelled as a counter that its use lowers, and nobody asked what else ends it. The debt beside it (`unprobed`) had an end for each space; the permission named no space.
- **The server is right.** `probes_owed` (quic recovery) is no such counter: it is one packet for each space that waits for its probe, spent by the first ack-eliciting packet of that space that does more than validate a path, dropped with the
  space's keys, and never the RFC's second datagram. An acknowledgment that comes before the probe leaves it owed. That is §6.2.4 ("When a PTO timer expires, a sender MUST send at least one ack-eliciting packet in the packet number space as
  a probe"), which has no exception for it. So nothing in the server changed.
- **Fix.** At an `Acked` act `probes` falls to the number of spaces that still wait (`probes_waiting`), and `sent_allowed` asks `past_window`: once a packet was acknowledged since the timeout (`pto_acked`), only a datagram with a
  probe of a space that waits (`unprobed`, its keys not discarded) goes past the window or the burst limit.
- **Class.** C6: a permission in the statement with no end but its use. For each such count, ask of every act whether the RFC's ground for it still holds after that act, and say in the clause which thing it is for.
- **Catch.** A proof: `critic::probe_spent::lemma_probe_kept_past_ack_rejects` (the history above) and `lemma_probe_of_another_space_rejects` fail if the end goes; `lemma_owed_probe_after_ack` fails if the clause takes the probe that is
  still owed.
- **Left** (row rec-probe-allowance): time alone does not end the second datagram, and a datagram that probes nothing lowers the count that a waiting space needs.
