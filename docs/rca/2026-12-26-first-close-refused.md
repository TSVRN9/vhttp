# The first close for a reason that ends nothing by itself was refused (cl-actok, 2026-12-26)

- **Defect**: `master::sent_allowed` let a datagram that elicits no acknowledgement go only if the connection was `ending` or it acknowledged news. A connection that the server closes for a reason it MAY close for (H3_NO_ERROR once stopped, the AEAD limit, a key
  update that came too early) is not `ending` before that close, so the CONNECTION_CLOSE itself was refused: a lawful server, ours too, broke the clause.
- **Escape**: the words said "or closes" (docs/master-theorem.md, MM-37), the clause said "or is ending". No lemma derived it for a life, so nothing noticed.
- **Class**: C12: a clause that refuses a lawful server. Such a clause shows when it is derived from the server's own lives, not when it is read.
- **Fix**: `some || only_closes(ps) || acks_news(a, ps)`. A close still needs its reason (`close_ok`), and an ending connection sends nothing else (the clause after it).
- **Catch**: a proof: `news::lemma_dgrams_news` derives it for every datagram of every life, from quic's `refusals::rec_tied` (a number owed an ACK had none of its space go since it came).
- **Evidence**: the critics MM-37 and MM-78 (`critic/acks.rs`) still refuse a lone ACK that answers nothing.
