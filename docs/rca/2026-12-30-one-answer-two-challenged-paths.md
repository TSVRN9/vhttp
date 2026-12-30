# One answer validates one of two paths challenged with the same data (fixed)

- **Defect** (row `mm-past-full`): `Paths::on_response` validates the first path that takes the data. `master::validated`
  counts an answer for every address that a challenge with that data went to. Where two draws give the same eight bytes (one
  in 2^64; `master::asks_anew` allows it) and go to two addresses, the statement has both validated and the server has one.
  Found by reading the code, proving `answers_kept`; `quic` `tests/path.rs` reproduces it.
- **Escape**: `response_data` asks that one taking path be validated (`exists`), and `takes_fed` and `frame_kept` except
  `other_takes`, so no proof had to say what happens to the second.
- **Class**: a lookup by a value taken to be unique, where the statement quantifies over runs in which it is not.
- **Fix first sketched, not taken**: validate every path that takes the data (RFC 9000 §8.2.3: the response validates the path the challenge
  was sent on, and it was sent on both). More than `on_response`: the callers say one path changes
  (`cids.rs` `on_path_response_v`: `newly_validated(q) <==> r.1 == Some(q)`, every other path as before), and so do the
  recovery reset (`ld_resp::resp_step`), `path_heard`'s steps, the frame's events (`RxRecEv::Validated`, one a frame) and
  `shell` `paths_resp`. Each needs restating over a set of paths.
- **Rejected**: the server not sending data that another path takes (the next of its four draws, else later). Where all four
  collide an owed challenge goes unsent on a turn that no excuse of `waits` counts (`bad_draw` is about connection IDs), so it
  needs a wider excuse.
- **Rejected**: folding the path slot into the eight bytes. The statement has the bytes sent be the bytes drawn:
  `master::drawn_at` (`x == ev_rand(h[q]).subrange(o, o + x.len())`), which `fresh_ok` asks of every PATH_CHALLENGE sent and
  `asks_anew` counts over (`shell` `outs.rs` proves both of the server). quic says the same of the draw (`cids.rs`,
  `c@ == rand@.subrange(96 + 8 * i, 104 + 8 * i)`).
- **Also**: `master::last_valid` takes `choose` among the addresses one act validated. With two, no server can be shown to
  revert to the one chosen. That is in the statement, and fixing the server does not remove it.
- **What that sketch had to replace**: validating two paths on one answer makes these `ensures` of `cids.rs` false, so
  they must be restated over the set of taking paths: `on_path_response`'s `newly_validated(q) <==> r == Some(q)`,
  `on_path_response_v`'s `<==> r.1 == Some(q)` and `p != q ==> path(p)` unchanged, and `on_path_response_rec_b`'s "at most one
  path validated" (`q1 == q2`), which one `RxRecEv::Validated` a frame rests on. The last is a removal, not a restatement.
- **Ruled** (coordinator): data that two paths would take associates with no one challenge (RFC 9000 §8.2.1), so it validates
  neither: `on_response` takes an answer only where one path takes it, `master::answer_counts` asks that no other address has a
  challenge with that data that still counts, every `ensures` of `cids.rs` stays, and `master::last_valid` takes the address of
  the last PATH_RESPONSE frame of a packet in place of a `choose`.
- **Done**: `last_valid` (`master::answer_frame`).
- **Also needed by the ruling**: a path drops a challenge once its answer is taken while it is the one out (`answered_path`),
  and `answer_counts` still counts it. Data of an answered challenge of path A, drawn again for path B, would then be taken by B
  alone, though the statement has two addresses counting it.
- **Fix**: each path keeps the data of its nine newest sent challenges, answered or not (`path::Path::sent`, tied in `path_ok`
  to its history: `sent_told`). `Paths::on_response` takes an answer only for the sole taker (`path::sole_taker`: it takes the
  data, no other path sent it among its newest, and if it did not itself, no other path takes it). `master::answer_counts` is
  `counted_at` (the old body) and no other address with a challenge with that data that counts. Server and statement agree on
  who counts: `counted::takes_counted` (`claims_told`). `response_data` has the converse (a path it validates is the sole
  taker), so no proof can leave the second taker unsaid. Tests: `an_answer_two_paths_would_take_validates_neither`,
  `data_of_an_answered_challenge_drawn_again_validates_nothing`.
- **Class**: closed for answers: the lookup by data is now one that asks uniqueness in the server, the statement and both
  directions of the contract. The other lookup by drawn bytes, connection IDs, is kept unique by drawing again
  (`master::bad_draw`).
- **Test fixture**: the pool of `shell` `tests/respond_g.rs` was an arithmetic progression (256 distinct eight-byte runs), so
  `rebound_client` had two paths challenged with the same data by its seventh address. It now draws mixed bytes, as a real
  source does. With a source that repeats, a path stays unvalidated until data no other path had is drawn: RFC 9000 §8.2.1
  asks for unpredictable data.
- **Open, seen on the way** (neither one the server's to reach, or both as rare as the collision):
  - `answer_counts` asks another address over `since_drop(a, x)`, the answered one over `a` cut the same way for itself: data
    a second address got before the answered address was last forgotten is not seen. This server forgets no path
    (`amps::amp_told`), so it cannot meet it.
  - `master::validated_by`'s "validated once more" reads the raw responses, so where two validated addresses share data the
    statement has both validated once more and the server notes neither. Both stay validated; only which was last differs.
