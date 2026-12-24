# Clauses of the master statement that left room for a bad server (C6)

Found by reading `master.rs` clause by clause against the RFCs as someone who wants to pass a bad server through (cl-witness). None was a
bug of the server: each is a history that a wrong server could have and that the statement accepted.

- **Defect**, by clause:
  1. `moves` (MM-94): any datagram counted as progress. A server never idle that owes a response could send PINGs for ever (RFC 9000
     §2.2, RFC 9110 §3.4 leave it owing the bytes). `sent_owed` counts only a STREAM or CRYPTO byte that is owed when it is sent.
  2. `taken_ok` (MM-95): the place `seen` at which a packet's datagram was taken up was free, so it could lie in a turn that was over, before
     the act that made the server discard the packet's keys (RFC 9001 §4.9.2). No `Tick` lies between `seen` and the packet now.
  3. `stateless_reset` (MM-96): its comment said that nothing else takes the draw a reset shows bytes of; no clause did. The random of a
     ServerHello could be sent in a reset on another path. `resets_apart` says it, proved of the server (`fed_once::lemma_unfed_upto`).
  4. `this_turns` (MM-97): before a life's first clock read a packet's datagram was compared with those of packets that opened, not with
     one that was refused, so a life born of a refused packet could take any other datagram's.
  5. `retry_made` and `retry_first` (MM-98): the connection ID a Retry gives could be of any earlier draw, or name a living connection;
     the client's next Initial then goes to that one and is lost (RFC 9000 §17.2.5.1).
  6. `frame_ok` for NEW_CONNECTION_ID (MM-99): the ID was compared with those in long headers of earlier datagrams, not of its own.

- **Escape**: the critic lemmas were written beside each clause, from the breach its author had in mind; no one listed the clauses against
  the critics, and a history that is *accepted* leaves no trace in any gate.
- **Class**: C6, a statement satisfied by more than it says.
- **Catch**: a critic lemma per item, named in the text of each; and the table of docs/areas/cl-witness.md, which lists every clause with
  the critic that refuses its breach, so that a clause without one is seen.
- **Evidence**: each lemma fails to verify against the clause as it was (its premises are met by a history the old clause accepts).
