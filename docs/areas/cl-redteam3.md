# cl-redteam3: the excuses added since 22cd726f6, attacked

| Excuse | Result | Where |
|---|---|---|
| `ten_busy` with `unfunded` (`held_up`, `all_busy`) | **hole, proved**: under 256 bytes of connection credit ten unsent streams excused an eleventh with nothing on its way; narrowed | `critic::held::lemma_starved_excuse_each_other_rejects` |
| `lapsed`, may close and cannot send | **hole, by reading**: a server that then opened packets or sent data was still excused; narrowed (`!works_on`). No lemma showed the old clause taking it | `critic::silences::lemma_goes_on_after_may_close_rejects` |
| `replied_first` / `error_known` | hole by reading, one turn wide; closed by cl-replyturn | `critic::refusals::lemma_reply_in_the_turn_rejects` |
| `errors_seen` with `was_opened(b, ..)` | hole by reading (the twin behind the one in error); open | row mm-twin-order |
| `id_draw_repeated` | wider than our server needs; open, no server can bring it about | row mm-id-any-cand |
| `path_failed` | the statement may refuse the server that RFC 9000 §9.3.2 asks for; needs a ruling | row mm-path-stays |
| `lapsed`, idle end and handshake deadline | a server that goes on past them is let off at the waits between; not narrowed: not checked that ours never takes a late datagram before its timer | |
| `Reset` waits while `clogged` | only SHOULDs are delayed (RFC 9114 §4.1.1, §4.2.2); left | |
| `shuts`, `stays_to_close`, `shut_unsaid` | no breach found by reading | |

What the merge of 6483048ca brought (`flies_with` in `retires_out`, `ends_in_given`, `anywhere`) was not attacked.

The causes of the two mended holes: docs/rca/2026-12-27-excuse-had-for-nothing.md.
