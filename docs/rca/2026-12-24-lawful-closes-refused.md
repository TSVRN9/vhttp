# The statement refused three lawful closes (cl-tlsens3, 2026-12-24)

- **Defect**: `master::may_close` had no ground for (MM-130) a NEW_CONNECTION_ID that contradicts the client's handshake ID, since it compared NEW_CONNECTION_ID frames with each other only; (MM-131) a RETIRE_CONNECTION_ID
  of our number 0 in a packet to that ID before our first long header, since `our_id` looks at datagrams sent only; (MM-132) CRYPTO data past the buffer when a later frame of the same packet fills the gap, since the
  buffer was judged once the whole packet was in. RFC 9000 §19.15, §19.16 and §7.5 let the server close, and ours does.
- **Escape**: `life_ok` is an open conjunct, so nothing compared `may_close` with the reasons the server has (`frame_may`, quic). Lifting D1 did.
- **Class**: C6, a state that no statement covers: an ID the handshake gave without a frame, and a moment inside a packet.
- **Fix**: `may_close` has the client's first ID as its number 0, `names_id` (the ID our transport parameters name), and `past_buffer` over each prefix of the frames.
- **Catch**: the proof that every transport close of a life has a ground (`closes_known`) compares the whole list; `shell::closing_frame` has one lemma for each of the three: `lemma_clash_acts`, `lemma_retire_acts`,
  `lemma_buffer_acts`. `critic/drops.rs`'s `lemma_groundless_close_rejects` still refuses a close without a ground.
- **Evidence**: those lemmas.
