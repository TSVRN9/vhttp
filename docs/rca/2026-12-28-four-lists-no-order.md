# The calls matched the history list by list, and in no order between the lists (wr-one-order, wr-stop-tied, wr-served-ended)

- **Defect**: in the statement. `wire::tallies` had four equations: datagrams sent, datagrams received, clock reads, draws. Each list was in order; nothing related one list to another. A process that sends an answer and then receives the question met it, with a history that has them the right way round.
  `Ev::Stop` was in none of the lists, so a history could have a stop at any place, or for no signal at all; and that every connection had ended (`theorem::all_ended`, an `ensures` of `run`) did not reach `served_by`.
- **Escape**: every clause of the master statement reads the history, where the order is right by construction. The one place where the history meets the calls was read as "the same things happened", each kind apart.
- **Class**: C6, two sequences compared by their projections. Projections of one order do not fix the order.
- **Fix**: `crates/shell/src/order.rs`. `acts` is one sequence of all that the calls sent, received, read and drew, and of the first sight of the stop signal. `follows` says that the history lists it: sends, clock reads and draws are the same sequence in both; a datagram's `Ev::Recv` stands after the call that gave it, and no
  other datagram was received between the two; before `Ev::Stop` there was a wait after which the signals' descriptor was ready. `tallies` has it as a conjunct beside the four equations. `Server::stop` now asks for the signal (`Seen::stop_told`), and `served_by` has `master_ended`: no connection is open at the end.
- **What the order really is**: a turn receives, reads its clock, draws, and then takes the datagram up, or leaves it for a later turn when the backlog goes first. `Ev::Recv` is the taking up, with that turn's clock, and all of the statement is written for that. So the two places differ, and `follows` says by how much
  (row wr-taken-not-received).
- **Catch**: `order::lemma_answer_first_rejects`, `order::lemma_stop_unasked_rejects`, `course::lemma_unstopped_rejects`; `order::lemma_follows_met_rejects` shows that the lawful order is taken.
- **Statement**: `order::follows` in `wire::tallies`, `host::master_ended` in `host::served_by`.
- **Sweep**: the other lists of `wire::Seen`: `asks`, tied to the turns by `asks_of` and to the clock reads by `Ask::after`, so each wait has its place between two reads. `Began::calls` is one sequence, in order.
