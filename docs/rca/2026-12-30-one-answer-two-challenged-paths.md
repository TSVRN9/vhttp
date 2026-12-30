# One answer validates one of two paths challenged with the same data (open)

- **Defect** (row `mm-past-full`): `Paths::on_response` validates the first path that takes the data. `master::validated`
  counts an answer for every address that a challenge with that data went to. Where two draws give the same eight bytes (one
  in 2^64; `master::asks_anew` allows it) and go to two addresses, the statement has both validated and the server has one.
  Found by reading the code, proving `answers_kept`; no test reproduces it yet.
- **Escape**: `response_data` asks that one taking path be validated (`exists`), and `takes_fed` and `frame_kept` except
  `other_takes`, so no proof had to say what happens to the second.
- **Class**: a lookup by a value taken to be unique, where the statement quantifies over runs in which it is not.
- **Fix, not made**: validate every path that takes the data (RFC 9000 §8.2.3: the response validates the path the challenge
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
- **What the fix has to replace** (not made): validating two paths on one answer makes these `ensures` of `cids.rs` false, so
  they must be restated over the set of taking paths: `on_path_response`'s `newly_validated(q) <==> r == Some(q)`,
  `on_path_response_v`'s `<==> r.1 == Some(q)` and `p != q ==> path(p)` unchanged, and `on_path_response_rec_b`'s "at most one
  path validated" (`q1 == q2`), which one `RxRecEv::Validated` a frame rests on. The last is a removal, not a restatement.
- **Ruled** (coordinator): data that two paths would take associates with no one challenge (RFC 9000 §8.2.1), so it validates
  neither: `on_response` takes an answer only where one path takes it, `master::answer_counts` asks that no other address has a
  challenge with that data that still counts, every `ensures` of `cids.rs` stays, and `master::last_valid` takes the address of
  the last PATH_RESPONSE frame of a packet in place of a `choose`.
- **Done**: `last_valid` (`master::answer_frame`).
- **Left, and what it needs beyond the ruling's words**: a path drops a challenge once its answer is taken while it is the one out
  (`answered_path`), and `answer_counts` still counts it. Data of an answered challenge of path A, drawn again for path B, would
  then be taken by B alone, though the statement has two addresses counting it. A path has to keep answered data in `past`,
  marked spent: seen when takers are counted, validating nothing. Then `on_response`, `response_data` and its converse,
  `answer_counts`, and the `shell` proofs over them (`counted`, `paths_resp`, `paths_agree`).
