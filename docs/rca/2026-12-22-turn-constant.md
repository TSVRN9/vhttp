# A per-turn bound whose constant hid its terms (MC-7, 2026-12-22)

- **Defect**: `Server::turn` ensured at most `x_turn` ticks, of the promised shape `c * d + c * log n + c`, with the last constant
  1.4e17. No datagram or connection the server admits comes near it, so the bound said nothing about `d` or `n`: a turn that
  scanned a megabyte per byte would have met it.
- **Escape**: each layer proved its bound below the next one's constant, and every constant was picked with room to spare.
  Nothing asks that a constant be close to what it covers. A reviewer's lemma showed it (`lemma_quadratic_turn_fits`: a turn
  quadratic in `d` fits).
- **Causes**, in the order of their weight:
  - every poll was charged as the dearest unit, a backlog pump, 1026 of them a turn;
  - the backlog pump charged 1 MiB of held stream events at each call, while it hands on at most what the call queued;
  - one constant served every connection call, so a getter cost as much as a datagram's pipeline;
  - each layer doubled the constant below it "to be safe".
- **Class**: a true bound that is too loose to be read. The same as a spec that holds trivially: the proof is green and the
  claim is empty.
- **Fix**: a poll is charged once per datagram sent (`turn_sent`), the events handed on are weighed by what the call queued
  (`EV_WEIGHT` an event and one a byte), and the calls have constants of their own by what they do: a getter, a copy, a
  received datagram, a sent one, a pump. A turn with nothing to do is at most 4.7e9 ticks, a datagram sent 1.7e8, a byte
  received 2.3e6. What is left is the work: two P-256 multiplications and a signature a handshake (1.1e8), and a turn's
  pumps. No cap on what the server accepts was loosened; one was tightened (`QS_STASH_MAX`: only a datagram of at most 1500
  bytes is kept for the end of the handshake, RFC 9001 §5.7 leaving the keeping to us).
- **Catch**: the shape is in the contract, `d`, `k` and `n` each with its own constant, so a term cannot hide in another's.
  The reviewers' two lemmas, false of the new constants, are the test of it.
- **Lesson**: a layer's constants are used by every layer above, and only the whole-crate run sees a covering lemma that
  no longer holds: after a constant moves, run each dependent crate whole.
