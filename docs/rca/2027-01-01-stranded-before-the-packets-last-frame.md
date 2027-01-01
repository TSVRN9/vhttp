# The connection was given up in the middle of a packet (fixed)

**Defect.** A NEW_CONNECTION_ID frame whose Retire Prior To takes the last ID the active path could use closed the connection at
once (`settle_ids`, by `rewrite_stale`). A later frame of the same packet that gives a usable ID was then never read. A client
that sends the two frames in that order in one packet is within the RFC (§5.1.2 asks that the IDs be retired, §19.15 has each
frame stand alone), and lost its connection without a word (§10).

**Run.** `crates/quic/tests/stranded.rs`, `a_later_frame_of_the_packet_gives_the_id_to_go_on_with`: failed before the fix
(Closed where Open was due). `a_packet_that_leaves_no_id_still_ends_the_connection` and
`an_error_after_the_last_id_is_gone_ends_the_connection_silently` hold the two ends that stay as they were.

**How it was missed.** The statements of the frame took "no ID left" as a fact of the connection after that frame, and the
verdict on the packet followed the frame that closed (`frames_judged`). Nothing said that the verdict "for want of an ID" is one
on the whole packet: it was proved of the server as written.

**Fix.** A frame only marks (`PendPieces::stranding`, ghost). After the packet's last frame (`on_frames_b`, `settle_stranding`),
if the active path's ID is still retired, the server goes to another path with a live ID, or closes silently as before. A close
that a later frame asked for is not sent where no ID is left to send it with (§5.1.2); where a later frame gave one, or another
path has one, it is sent. Which packets are closed for, and with which code, is unchanged. The statement (`master`) is unchanged.

**Class.** A decision that the RFC lets depend on what follows in the same packet, taken before the packet ended. The other
closes that a frame decides are those for an error, which the RFC lets be taken at the frame (§11), and the peer's own
CONNECTION_CLOSE. The silent close for want of an ID has one site now, `strand_here`, reached from the packet's end alone:
`strand_active` has no other caller, so no frame can take it again.
