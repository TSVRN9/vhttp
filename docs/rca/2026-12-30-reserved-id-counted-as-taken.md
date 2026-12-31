# An ID reserved for a path nothing was sent to counted as taken (C10)

**Defect.** RFC 9000 §9.5 bars sending one connection ID to two addresses; §10 lets an endpoint discard a connection only when it has no path it may send on. A path takes a
client's ID when it is heard, before anything is sent to it: a datagram that only probes is acknowledged on the active path. When the client then retired the active path's ID with
no unused one left, `rewrite_active` (crates/quic/src/conn/cids.rs) took the reserved ID for one in use and closed silently (`strand_active`), though no datagram had gone under it
and the active path was validated.

**Fix.** `Path::lone` (crates/quic/src/path.rs): the ID was given fresh, to this path alone, and no datagram went on the path since. A share clears it (`share_dcid`,
`take_current`), a send clears it (`on_sent`). Before it strands, `rewrite_active` takes a `lone` holder's ID back (`lone_holder`, `take_held_back`).

**Escape.** The close was judged lawful from the code: `stranded` says that no unused ID is left and no other usable path holds a good one. Nothing asked whether an ID that a
path holds was ever sent. The master theorem has no arm for this end over two addresses (`gone_excused` excuses a moved client), so no proof looked.

**Class.** C10: a state kept for what was to be done ("this path will send under it") read as what was done.

**Catch.**
- `wf_log_paths` (`dgram_spent`) and `hist_open` (crates/quic/src/conn/hist.rs): a `lone` path's ID was never another path's, and no logged packet went under it there. Every
  operation of the connection is proved to keep both.
- `crates/quic/tests/stranded.rs` `takes_back_an_id_that_nothing_went_under` closed (`Closed`, expected `Open`) on the code before the fix.
- The theorem's side, `no_path` at every stranded state of a moved client, is row cl-gonemoved-stranded.

**Statement.** None yet: `master::gone_ok` over a moved client is still excused (row cl-gonemoved-stranded).
