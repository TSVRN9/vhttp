---
name: theorem-clauses
description: Use when stating or proving a clause about a whole run, history, log or life (crates/shell master.rs, accounts, accounted_by, step relations, invariants over logs), when lifting a proved ensures of quic, quictls or tls to the server's own lives, or when changing master.rs.
---

# Clauses of the master theorem

`master::accounts` (crates/shell/src/master.rs) states the server against the RFCs. `accounts_proved` holds the conjuncts that boot, turn,
part and stop ensure of the server's own lives. docs/master-theorem.md has a row per clause with what is left.

## Lift a clause
1. The layer below ensures it of its step or its log. If it only has it in an invariant, add the ensures there first.
2. The shell has it over the run (`server_ok_run`).
3. The lives are one spec fn of the run (exact.rs: `led_of`, `lives_are`), so a lemma takes the run's clause to master.rs's own clause.
   lifted.rs and numbers.rs are short examples. One new module per clause.
4. Split a clause proved alone out of `life_ok`, as `life_timed` was; `life_ok` still includes it. Add it to `accounts_proved`,
   and to `life_proved` (critic/get/whole.rs), or the critics' lawful history no longer meets it.
5. Ask what makes the clause true today. `goaways_ok`'s "read before the stop" held only because no life had a read yet: say so in the
   area's doc, and prove it when the acts come (parted.rs, early.rs).
6. A clause must outlive the connection's Open phase and its slot: a step fact stated only "while Open" (`h3s_told_kept` was) is
   lost at the close, and a life whose slot is gone keeps only what the predicate itself carries (`parted::stayed`: the same acts, or `Gone` after them).

## A clause the layer below has not proved yet
Do not wait for it and do not leave its clause out. Give the trait a `spec fn capped() -> bool` (or such a name), put the clause on every method as
`Self::capped() ==> ..`, and let the implementation say `false` with the row's id. The layer above is then proved now, under the flag, and the day
the implementation says `true` nothing above it changes. While it is false the clause claims nothing: the row stays open, and the clause is no
conjunct of `master` (`peak_ok`, docs/areas/cl-m7.md).

A clause about what one turn does more than once ("no other Retry of its turn"): a turn takes one datagram, so two datagrams received have two
clock reads (`once::lemma_one_a_turn`). The other thing is then not there at all, and nothing has to be proved of its bytes.
A new conjunct of `accounts_proved` also goes into `critic::get::whole::life_proved` with its lemma (both accepted histories, `critic/retried.rs` and `critic/get`, take it from there) and
`lifted::lemma_accounts_proved`.

## A clause about when (a deadline, a wait)
- The log of what was sent has no time. The units have it: fold over them, and change no type below.
- Which list of lives: a PTO is read off the recovery acts, which only the whole lives have (`woven::whole`), so a clause with a PTO in it goes in `recovery_proved` (its lemma in home_end.rs, and
  `lemma_recovery_is` of critic/get/whole.rs). One without goes in `accounts_proved`, and then needs a lemma in `blind_*.rs` too, called in `blind_rest::lemma_blind_proved`.
- A timer unit ends in the state it leaves, but its ground (`v_deadline_passed`) is of the state before it. Read it there.
- A unit that ended the connection has no recovery acts. If a later act shows that the connection was open (`works_on`), the acts at the earlier point are settled; use that in place of "it is open".
- Put what every lemma of the induction takes of the run into one opaque predicate (`gone_told::run_told`) and make each conclusion opaque. The lemma that joins them then has only atoms.
- "Dropped with a ground" as a disjunction: show with a history that none of its arms is always there (`critic::gone::lemma_hasty_rejects`).

## Three ways a statement says too little
- **None missing.** "Every entry is right" is met by leaving entries out. Say that each thing that happened has its entry, too.
  "Each packet in the list opened" (`walk_ok`) is met by an empty list: let the list be a function of the state and the datagram (`qs_drops::opened_by`), not a bound variable.
- **Free witness.** An `exists` or an unbound variable claims nothing. Name the witness from the views before and after the step
  (docs/rca/2026-12-23-free-witness-closes.md).
- **Wide excuse.** For each "or it was dropped, gone, full", ask what a server that always takes that way out gets past. An arm proved of a connection that has ended tends to say what came in (any token given); ask what the server still holds there, and if no invariant says it in that phase, extend the invariant (`rfc_tokens::tokens_given`).

## Three ways it says too much
Until someone tries the proof nothing shows that our own server breaks a clause. For each duty ask what a lawful server does with:
- **a packet late or twice there**: its ID is retired, its keys are gone, its connection too; or it is a copy of a client's first.
- **a packet for another**: a second connection ID in one datagram, a reset token beside a packet that opened.
- **what no lawful peer sends yet**: a second key update before the first was acknowledged. Look in the RFC for the rule on the sender (a MUST NOT for the client) and make it the duty's premise, in the terms the acts have
  (`may_update`: a packet with a lower number was opened under the keys before); docs/rca/2026-12-25-update-owed-too-early.md.
- **nothing it can do**: the amplification limit, no ID to send with, the client's credit. Use the same excuse in every duty (`may_answer`).
Never ask for what holds but by chance (HMAC without collisions, random IDs that differ across turns): it cannot be proved.

## Change master.rs
A number or a place kept in a `Life` says nothing until a clause ties it to the bytes (docs/rca/2026-12-24-master-refused-and-let-through.md).
A comment that says what the server does is not a clause: look for the one that says it.
`stopped`, `was_drawn` and other `exists` over the history make `act_ok`'s users slow: prove them in a lemma of their own.
It is what a reader must trust. Show the lawful history it refuses or the bad one it accepts, fix it from the RFC's text, and add a
lemma in crates/shell/src/critic that refuses the bad history. Check that some history meets the critic's premises. Moving a clause must
leave `accounts` as strong as it was. For a clause that was too strict, name the lemma after the old rule it
refuses (`lemma_every_number_kept_rejects`): tools/proof_callers.py wants a caller for every other name. Push such a change by itself, with the clause in the subject.
A lemma that puts an accepted history together: no `hide` (each adds an axiom over every spec fn, see verus-proof-techniques 14), one
`spinoff_prover` lemma per clause, said of any `at` and `ls` with the facts it needs as `requires`; `critic/retried.rs` is one.

## A clause about why, or about what must not go on (D1, D2)
- **Read it off the record, not off the step.** At each datagram sent there is a connection whose log is the acts' so far (`grounds::ground`, by induction). State the fact of that connection, and translate it to the acts only where the
  clause is said (`reasons.rs`, `ends_on.rs`). An invariant over acts has to be carried through every act; one over the log is kept by every call for free.
- **"Open ⇒ P" as an opaque P** (`clean`) and the implication beside it: the last datagram before the end needs P of a connection that has ended since.
- **The run has step relations only, no `wf`.** A fact of the glue's invariant reaches the shell when it is a conjunct of each step (`unbroken`), or in the relation that every call carries already (`conn_why_kept`).
- **Growth of a log pointwise** (each entry of the old is one of the new), not as an equation over `subrange`.
- **Both directions of a table.** `judged.rs` (what quic closes for is in the master) and `frame_ends.rs` (what the master ends for, quic must): each found cases that the other could not (MM-130 to MM-132, MM-133).
- **One word for two questions.** "Which code fits" and "must it end" were one definition, and three SHOULDs became MUSTs. Ask of each use of a definition which one it needs.
- **A clause proved alone leaves its exceptions out by name** (`close_known`, `may_pass`), each with its row; an `exists` under a `forall` goes in a spec fn of its own.
- A new conjunct in a step relation breaks the critics that build one step from another (`critic/keys.rs`): run them, they are not callers.
- **An invariant over a history beats a clause on each step.** "Every number acknowledged is one a packet processed names" went into `conn_inv` (`named_told`), and quictls and the shell needed no step lemma for it; the plan had been
  to say of each call of three crates how those numbers move. Look for the fact that holds of every state before lifting how one step changes it.
- **Two layers that name one thing differently** (a key phase by its first packet number, a generation by its count) are joined by an invariant of the outer one, with the inner one's fields in it (`phase::in_phase`).
- **An open arm needs its condition, all the more under an `exists`.** An arm "c is this code (open: why)" is honest for a fixed `c`, and a free witness where the clause says "some code is known" (docs/rca/2026-12-25-open-arm-as-witness.md).
  Put in the arm what can be proved, and check that the critic's premise can be met.
- **Say a limit or a parameter by the record at the end of the step** (`few_told`: the connection's own record implies the log's), not by a state in the middle of the call: a middle state under `exists` is tied to nothing.

## From cl-recov2
- An upper count for a limit and a lower count for an excuse are two folds. One fold for both makes the clause refuse a lawful run (B6: `bytes_from`).
- Put a fact of a table into the step that uses it, not into an invariant of every view.
- Before threading a new relation through a crate's ops, read what each `conn_step_*` says already.
- Where acts of two sources share one list, order them so that the act a verdict is about stands first (a datagram before the steps that send its packets): then "sent before" is a prefix fact.
- An invariant between acts and a state: say it for one step in one module, carry it over the order of the steps and over the run in another that never reveals it (`shell::decided`, `judged_run`).
- **Look for the act before you lift the clause about it.** `forall|i| acts[i] is X ==> ok(..)` holds of any list with no `X`. `reset_ok` looked ready to lift; `shell::exact` never writes a `Reset` act (docs/areas/cl-recov2.md, D5). Grep the
  step fn that makes the acts for the constructor first.
- **A `forall` over a fold's values, in an induction over that fold: an opaque name.** `forall|j| .. led_of(run, units, k).0.ls[j] ..` as a loose premise made Z3 unfold the fold (`acked_run::lemma_named_upto` 150% to 179% of the cap); named
  `none_opened(w, w2)` and opaque it passed (dev, seed 0).
- **A tally of the acts against a counter of the state: relate call by call, transitively.** `quictls::qsg::worn::worn_on(a, b)` (the count does not fall, the generation does not go back) is opaque, has a lemma for each call, and the shell
  carries `tally <= count` over any unit by the one relation; only the send opens the counter (`shell::worn`).
- **When a merge puts new acts after a unit's, keep the unit lemma over the old step and add one lemma for what was appended.** `exact::acts_next` became `said_next(moved_next(..))`: `amps`, `plain`, `attributed` now reveal `moved_next`
  alone, and `lemma_said_amp`, `lemma_said_plain` carry the fact over the appended acts through `h3_told::says`. The induction then needs a step lemma of its own (`amps::lemma_amps_step`; 150% to under 40%, dev, seed 0).

## From cl-recacts
- **A mark that the code sets late: say when the code must have set it.** `app_limited` is right only after a poll that sent nothing. The clause "the window grew only if it was used" needed a closure of the run (no poll is left off,
  `shell::flushed::polls_end`) beside the relation of each unit. Split such a run relation into the part of a poll and the whole one.
- **Two facts, one for the end of a unit and one for its middle.** "Nothing left since the window was full" breaks with the first send of the next poll; "all that is acknowledged left before it" holds until a packet is opened. An ACK
  comes only after the poll ended, and then the first holds again (`home_full::just_met`, `met`).
- **One weave lemma for "every new act satisfies q".** `home_full::goes_on(b, g, q)` over a `spec_fn(Act) -> bool` serves several clauses and births alike, with q given of each step's acts and each entry.
- **"A step of this kind exists since" composes over histories; a fact about the final state does not.** `ld_marks::unmarked`, `renewed`, `marks_last`.
- **A proved clause is implied by `act_ok`, and named.** Where `act_ok` is too strict, prove the weaker clause that lawful servers keep, show in the critic that `act_ok` implies it and that a bad history is refused, and open a row for
  the difference (`grows_met`; the clause was then put right, MM-140).
- **`rx_log` carries a fact about one packet up to the lives.** Say it in quic of `n.rx_log.last()`, relative to the step's two states (`rx_followed`); a refeed or a quiet step then takes a two-line lemma each. In shell the packets of
  the whole acts are those of `rx_log` (`roads::lemma_plains_told`), and act and packet are matched by their place from the end.
- **State facts on the history's own state (`ld.now_state().v`) for users outside quic**, not on the connection's field that equals it.

## From cl-stmt
- **A premise that a proof needs and no RFC gives is a finding on the statement.** "Had no probe timeout before", "the window was not used up": each stood for a history of
  a lawful server that the clause refused. Write that history first, as a critic lemma named after the old rule (`lemma_path_pays_probe_rejects`); then mend the clause.
- **One count for two rules is one too few.** How many datagrams a timeout lets past the window (two), and whether a space still waits for its probe, moved apart as soon as a
  datagram of a third kind was sent. The same with "may close" and "must close".
- **Say which state a clause reads: before the act, or when the thing it judges happened.** Three of eight findings read a count of another moment.
- **An act for what the server could not do** (`Act::Path`): where a duty has an exception, let the acts say that it was used, and check the exception there.
- **Each arm added to `act_ok` puts some lemma over the cap that unfolds it whole.** Split at once: the part's lemma (`opened_ok`, `sent_allowed`), then one step with that part hidden, to `act_ok`.
  The modules you changed do not show them all: only the whole-crate run does.
- **After you loosen a clause, ask what else it lets through now.** Two of eight had to be tightened at the merge: `path_ok` let the connection jump to any validated address
  though its own path was usable, and `unneeded` excused every request after a stop, also those below the GOAWAY. For each new arm write the breach nearest to the lawful history, not the old breach alone.
- **An `exists` over a place in the acts carries over to the lives with recovery's acts by `blind_rest::lemma_cut`**; the places need not be equal. A new conjunct of `accounts_proved` needs a lemma in blind_rest.rs.

## From cl-r8
- **From a view of the run to `until_tick(l, at)`.** `life_ok` judges a wait by the acts before its `Tick`. State the fact at view `k` of the life led there, of the history and acts alone where it can be (`used::all_taken`: then it holds of
  any life with those acts); `waited_lives::lemma_found` finds the same acts in the final life, by the tick that the wait's clock read adds and that `ticks_ok` makes the only one. Responses and `tp` stay (`lemma_life_kept`).
  Other duties at a wait (row `owes-lift`) can take that lemma as it is.
- **"Nothing is left" needs "nothing is dropped" below.** At rest, HTTP/3 has no request to answer; that no request was lost on the way is an invariant of its own (`quic::h3s_quits`: heard and not written means it can still be
  answered, asks for nothing, or was reset). Look for it before the lift.

## From cl-causes
- **A MAY-close that is hard to justify: look for a SHOULD that lets the server not need it.** The count of retirements lagged the client's ACKs by a step, and five layers of bookkeeping were planned to make it exact. RFC 9000 §5.1.2 also says to
  limit what is not acknowledged: the server now holds the rest back (`PeerCids::retire_ready`), closes for none, and the clause's open arm went in two hours. Then the statement names the permission that ours does not use (`close_known`).
- **"Nothing had to end it while Open" and "nothing is logged once ended"** give an at-once clause by one induction over the units (`shell::timely`, quictls `ended_still`). For an open connection a "why did it close" premise is
  vacuous: split open from ended before you weaken the cause.
- **State a new proved conjunct in exactly the form the ideal clause implies**, or the critic's lawful history needs a premise of its own (`critic::first::none_piled`). Where the proved clause is stricter than the RFC on purpose, that premise says so.
- **Name the instance of a `forall`, and the life**: a clause that reads a growing field of a life is said "for every life that l grows to".
- **A fact of a state in the middle of a call goes into the step relation that names that state** (`qs_aead_close`), not into the views before and after.
- **Count by a measure that each packet enters once**: failed + taken + held (`worn_out::reach`).
- **A new conjunct of `accounts_proved` or arm of `close_known` needs its lemma in `blind_rest`, `blind_early` or `blind_first` too.** A clause that reads recovery's acts (`is_acked`) does not carry over: the shorter life has no such act.
- Before you strengthen a relation, read the arm of its spec that leaves something out (an unsealed packet, a refused one): the proof fails there first.

## From cl-r9
- **Look for a predicate that already travels the whole call chain** (`cids_kept`, `taken_same`, `unbroken`) and that takes the arguments you need: put the conjunct there. `refused_said` in quictls' `taken_same` cost a
  handful of `conn_close_kept` premises; a relation of its own would have gone through every op. Before you add an invariant, grep for it in the ones there (`told_upto`).
- **A fact that a call's steps imply needs no new ensures**: prove it after the fact from the composed step relation (quictls `resets.rs`, `worn_out.rs`).
- **A second opaque predicate beside a per-frame one, not a conjunct in it.** A conjunct in `reasons::known_so` sent two lemmas over the cap; `first_so` with lemmas of its own cost nothing. A clause that a critic shows not to
  follow from `life_ok` goes beside `life_ok`, too.
- **A refusal's reason across composed steps** is said of the first state or of the datagram, never of a state between.
- **"Nothing new came" is `<=` of the ends, not `==`.**
- **A code that a statement asks for "after a violation" counts only what was processed.** A packet is one act, and the server stops at the frame it closes for (`frame_closed`): a clause that reads the whole packet refuses a lawful close.
- **A clause that a proof carries exactly may be dropped by the statement only**: before a row is called hard, read what the last lemma has in hand.
- A run induction can carry two per-datagram facts for the price of one: bundle them (`early_told`, `worn_told`).
## From cl-owes3
- **A clause at a view in the middle of a run: cut the run there.** `life_ok` judges a wait by `h.take(at)`. `cut_run::lemma_cut` has the first `k` units of a server's run be a server's run of `run[k].hist`, and
  `lemma_cut_lives` has the lives, with and without recovery's acts, be the same there. So a lemma stated of the end of a run holds of any view by that view's own history: no lemma that a fold over the acts reads only
  the front of `h` is needed (`resting::lemma_cut_home`). A new conjunct of `server_ok_run` needs its line in `cut_run.rs`.
- **A unit given up for want of something: ask which part of it needs that.** A datagram of a live connection was dropped when no fresh connection ID was left, though only
  issuing needs one, and with it went the count of its bytes (RFC 9000 §8.1). Often the callee refuses the bad input harmlessly already (`LocalCids::issue` refuses an ID it
  issued before): give it that input and prove nothing comes of it, so there is no second step relation and no count-only call (docs/rca/2026-12-28-starved-draw-drops-a-datagram.md).
- **Read each excuse of the statement against the gate it stands for, term by term, before proving.** Five clauses of `asleep_ok` refused our lawful server and none had been seen, for no proof met them: a table of quic's gates and
  the statement's words (docs/areas/cl-owes3.md) found each in minutes. Look also for the twin: `window_met` had been put right (MM-140) and `room_on`, which reads the same limit, had not.
- **Hides, once more (moves 14 and 24 of verus-proof-techniques).** `resting::lemma_taken_at`: 105% of the cap with three `hide`s, 9% with one. `cut_run::lemma_cut_closes`: over 150% with three, 26% with none.
- **"Sent until acknowledged" is one lemma over any set of claims, not one per frame.** Say what counts as sent and as acknowledged as a predicate on claims (`conn_marks`), carry one invariant (a claim that counts as sent is in a packet
  in flight, or in one whose report waits, or was acknowledged: `ld_set::set_held`), and each new frame costs a line of the predicate and what its owner knows of it (`streams/told.rs`).
- **"Nothing is owed" asks for both directions of a record.** That what the code counts as acknowledged was acknowledged serves "sent until acknowledged"; that what was acknowledged is counted serves "why does it still wait". The second needs a
  ghost of what was reported (`Marks::heard`), since the code's own sets are merged and dropped.
- **An exception in `lifted` is a finding, not a trick.** When the server waits for a reason the clause does not know, name the reason of the acts (`held_up`), lift the duty with it, write a critic that refuses the server without it, and open a row that
  asks for the ruling. The proof goes on, and the statement is not changed by the one who has to prove it.
- **Look for a relation that every step has** before a new invariant of the streams: `peer_limits_kept` and `rx_judges_kept` are in each of the step relations, so a conjunct there reaches the connection with no new thread.
- "It went on" (`works_on`) lets off the server that sleeps on its work until the connection is gone: nothing comes after. A timeout tells it too: gone
  for no other ground, and later than the wait, it was open at the wait (`open_from`, `timed_later`; `open_until.rs`).

## From cl-refusals
- **A duty's exception names the decision, not the frame that shows it.** "We reset it", "a GOAWAY turned it away" read off the frames sent are false while the window holds the frame
  back, and the duty comes back for what the server gave up. Say why it gave it up (`stream_error`, `turns_away`).
- **Make that exception the ground of the duty that replaces it** (`owes_reset`), in the same words: then a server that does neither owes the other, and the exception needs no
  condition "while it cannot go". The same words are missing in `frame_ok` too: look there for the frame that goes first, or in one datagram with its reason.
- **`l.out` is what was written by the end of the life.** No act says when. An exception read from it needs a duty beside it, or a limit that the acts show, or a life claims what is never sent.
- **A critic lemma that opens `owes` goes in `critic/debt.rs`**: the same three lines went from 17% to 150% of the cap in another module, with what an `use` there brought in.

**A liveness bound that leaves out bad steps one by one needs a server that loses one step for each.** `master::moves` drops each unlucky turn from its count; the rotation went on after such a turn, so each cost a round, and the clause was
false of the code while `no_wait_over` (which priced a round) was true. Compare the price in the run's bound with the clause's exclusion before the lift. A bound on extra steps relative to the turns (`few_asides`) does not help either, since the
left-out turns count in it: use one over the whole run (`asides_few`).

**`asleep_ok` at a real sleep is not enough for a bound under load.** A loaded server never sleeps. State it at every clock read, with what the queue and a due timer have in hand left out by kind (`moves::lives_asleep`, `keeps`).

## From cl-received
- **An excuse "the connection was over" is true of any life at the end of the history.** It has to say why it ended (`was_over` with `end_known`), or a server that goes deaf passes.
- **A "MAY" in the RFC is no duty**: before a clause owes something, find the MUST. The stash of early 1-RTT packets (RFC 9001 §5.7) owes nothing; what is taken from it must still be right.
- **Split a run's lemma in two: what the run says of two views, and a lemma over the views.** A clause on the history alone uses an existential cut ("from some act on") where the run has an index.
- **A stricter excuse fails for a connection that is closing already**: split by phase, and keep the wide form only where its reason is written beside it (`failed_shut`).
- **"A packet with X opened" is not "X was processed".** The server stops at the frame it closes for, and what stands behind it in the packet was never read: ask of each clause over `frames_in` what it does with that packet (`after_theirs`,
  docs/rca/2026-12-26-close-behind-an-error.md).
- **A reason named by its kind also needs its place.** "A close again only for an error" let an error count that came after the client's close. When you loosen a clause for "X, then Y, in one packet", write "Y, then X" as
  the first critic (docs/rca/2026-12-26-reason-after-the-close.md); the fact below (`lawful_at`) often has the place already, and the lift drops it.
- A count per address: "what is owed on each path is at most the statement's own count", and "0 is at most the count of every address that no path has".

## From cl-soon
- **"It is used soon" needs a number that no call raises and each serving call lowers** (`streams::turns_left`, `h3s_ahead`). State it as a clause of the step relation (`turn_by`), carry it over the run, and the count of calls is that number at the start.
  Name what the number is of (this byte, this request): a sum over all streams goes up with whatever else comes in.
- **A premise about a state at every moment is often false for a few moments** (`replies_due`: no output waits). Before you ask for it, run the client that makes it false. Then ask how long, not whether, and leave the count room for it.
- **An attack that fails must fail for the reason you write down.** Vary what the attacker holds back (its first burst, its pace, its acknowledgements), and check that the test's server does all that the shell does between datagrams.

## From cl-actok
- **Name what is not proved in a `*_left` predicate beside each arm**, and prove the arm from it: the theorem is whole from the first day, and what is missing is code that can only shrink. Each conjunct names its open row.
- **Judge a datagram at the state right after it**, not at the end of the call: a call may send several and then close, and the state that gave the reason is gone.
- **Before a hard proof of a reason, look in the code for a simpler, stronger one.** That no STOP_SENDING of ours meets a stream it may not came from one constant (`OPEN_UNI`), not from the history of the streams.
- **A new fact of every call goes into a relation that every call already composes**, stated as an equality of a fold, and made transitive with the order of the phases in it.
- **Acts of one life at two views are equal only up to `blank`.**
- **A state after a step is not a state after a poll**: `slot_sound` holds what only a poll restores (`tokens_held`); between them use `slot_fit`.
- **A new fact about a packet: put it in a ghost trace that already runs through the layers, as a new event** (`AmpEv::Used`). A new conjunct or parameter has to be threaded through each of them.
- **State a fact about each step of a history, not a set carried along it.** `ld_reported::step_anew(r, i)` stays true as the history grows, so it fits into a predicate that runs along the chain already (`polls_on`), and only the ends of the chain need a proof.
- **An append-only fact of recovery at a view** goes by induction over the views with what sent the acts (`fits_run::lemma_low_upto`), when the slot's invariant is known only after a poll.
- **Quantify over a named existential predicate** rather than over extra `Option` variables.
- **An rlimit failure in a lemma of two calls is often a missing hypothesis**: ask for the failed precondition alone before splitting.
- **A stored struct that grows** changes the memory constants: check `conn::mem` first.

## From cl-replies
- **A premise about the server's state that no clause of the statement gives: first ask whether it is false.** Both halves of `replies_due` were half false (a queued GOAWAY, dead queue entries). The fix in the server (what cannot be sent leaves the queue; what waits on another
  stream does not count) made the proof short, where a count of pumps would have been long.
- **Say why, when the server gives up, at the moment it does.** "The response was refused" could not be lifted from `cancel` afterwards: keep the refused response and the request it answers in a ghost of the glue (`SpecRefusal`), and one invariant that it is the one owed.
- **From a state to the acts: one lemma of one connection and its life (`owed::known`), with a disjunction of the master's own words as its conclusion** (`not_cut::excused`), then a second lemma for the final life. The arm that depends on the history (a GOAWAY after the stop)
  stays in the words of the state until the second lemma.
- **A clause that `known` gives at a view, carried to the final life:** grow the life (`named::lemma_later`), not the run: a fact about `l.out` needs `life_grows` and one invariant of the final life (`parted`), no induction of its own (`away::lemma_away_stays`).

## From cl-wake
- **An `exists n` for "when it ended" has to be tied to something seen.** "Kept for three PTOs from some point after which it did nothing" is met by the last word before a long silence. Tie it to the act that shows the end (the first close is sent at that time).
- **The moment may lie inside an act** (`Act::Opened` is a whole packet): state the least and the greatest over the frames (`kept_upto`), or leave that case out of the clause and say so in its comment and its row.
- **Prove the bound of your own server early; it finds the clause's mistakes.** `kept_cut` counted a backoff that recovery had dropped before the packet's first frame (MM-186): no critic had thought of it, and the first try at the lemma did.
- **State a new clause for the part that is provable, with a guard in the acts' own words** (`took_last`: the last packet taken, its datagram's first), thread it through the critics, and only then lift: the guard says in the row what is still missing.

## From cl-redteam
- **Try an excuse about a resource with a little of it left**, not only all or none: "less than a piece of credit" held of every stream at once, and they excused each other (docs/rca/2026-12-27-excuse-had-for-nothing.md).
- **A permission is no excuse until the acts show it was used** (`lapsed`: `may_close` and `!works_on`).
- **Of each excuse ask whose it is.** "The server is full" was made true by strangers with forged addresses (`crowded`, twice), "bytes of a connection" by connections that had ended (`held_for`). Tie an excuse to a client that showed
  itself (`shown`, `tls_over`) or to a life that is not over.
- **"It has none" is no excuse until you say who took it.** `path_followed` and `no_fallback` let the server off a path with no connection ID; the server itself had taken the ID away for an address
  that proved nothing (docs/rca/2026-12-28-validated-path-robbed.md). Read every writer of the field an excuse reads, then put into the excuse what only the peer can do (`taken_back`), and into the invariant that the server
  does not do the rest (`home_ids`). Say who had it from the history (`cid_held`): the state no longer shows it.
  An excuse of a step ("none was unused") is asked of the state BEFORE the step, or the step can make it true (`p10a::fallback_home`, `none_before`).
- **An unproved clause beside a proved one: compare them.** Where the proved one is laxer it is often right, and the full statement refuses a lawful server (`gone_waited` against `due_at`).
- **A deadline clause says what holds when the wait begins** (`wakes_for`): "it woke in time" is met by a server that then goes on as if nothing were due.
- **A duty "at once" needs an RFC sentence.** Without one, give it the exception that the code has (`kept_back`), read off the acts, and refuse the server that waits though the client acknowledged all.
- **An open arm often closes by one conjunct in the reason that already travels** (`few_uni`, `closed_for`). Look whether a private invariant has the fact (`done_told`) and export it through `qs_inv` before you plan an induction.
- **Fetch the integration branch before each row you take, not only before the handover.** Three clauses and two rows were done twice here, since another area landed them while this one worked; the area docs of the branches under way name their rows.
- **A new `pub spec fn` in master: grep its name in every file of `master*` too.** A second one in a submodule compiles there and gives another function to who globs `master::*`.

## From cl-recvfix
- **A verdict on what came "after" needs both sides' first moment.** "A close is allowed once the client closed" let the server close twice with a code whose ground came after the client's close. Ask where in the acts the ground first holds
  (`master::ours_first`), not whether it holds at the end.
- **The converse of a clause over a log is an invariant of its own.** "Every ID marked as used was sent to" (`used_sent`) was carried; "every ID sent to is marked" (`cid_went::log_marked`) was not, and only that one says that a reset is not
  passed over. In quic it went into `q_tied`: every op already hands that on, so three frames gained a clause each and no exec fn changed. Check the `sat` witness of the send at once: it had to say under which ID its PING goes.

## From cl-audit
- **Put the time that passes into both sides of a deadline.** `idle_end` read well ("three times the current PTO") and never comes: the PTO doubles while one waits. Write when the next step is due and when the deadline is, after n steps, and compare.
- **An upper bound copied from the code's own formula says nothing of the code.** Take it from the RFC's sentence, and cite the one that bounds from above, not only the one from below.
- **"As of the datagram" and "as of the packet" are two moments** (MM-195): the keys that open are the first, what may still be processed the second.
- **Neither `scripts/dev.sh MOD/FN` nor `cargo check` compiles the caller of a new critic lemma**: a missing import in `critic/mod.rs` was pushed twice. Keep the finding's guard beside its lemma, and see `quick.sh shell` past its first two minutes before the push.
- **To show that a premise is not vacuous, prove that the statement implies it** (`critic::premises`): then every accepted history meets it.

## From cl-final
- **An open premise is an implication in `ensures`, in one named predicate** (`assembly::unproved ==> master`), never a `requires`: unverified code calls the entry points. Show that the predicate can be met (`lemma_unproved_boot`), and
  say in docs/master-theorem.md of which lawful runs it is false: there the implication says nothing.
- **Derive before you assume.** `asleep_ok` at every wait looked like a premise beside `lives_asleep`; it follows from it, with what the run says of the clock's unit (`assembly::lemma_slept`).
- **A theorem that joins large specs: one opaque name for each conjunct, one lemma that proves it, one that unfolds.** `lemma_accounts`, `lemma_life` and `lemma_received` ran out (150%) with five to eight `hide`s in one body; cut so, all but one
  are under 7% (dev, seed 0).
- **Do not start a carryover id with a word that a document's name starts with** (`master-`): carryovers.sh then reads every `docs/master-theorem.md` in a comment as an id.
- **A state that no act shows, by the reason that its absence would have.** That a connection was open at a wait looked provable only from what it did later (`works_on`, `timed_later`), one lemma for each way to end.
  A connection that is not open has a reason in the acts at every view (`over_why::lemma_end_known`), so acts with no such reason are of an open one, whatever came later (`master::open_then`). Look for the
  lemma that proves the opposite state's reason before you list the futures.
- **A lemma of a merged branch may gain a premise or a case that `cargo check` cannot see** (`lemma_gone_how`: `one_clock`, `failed_shut`). After a merge run dev on each module that calls a lemma the merge changed.
- **A premise shrinks before it goes.** Where the account proves a clause but for some cases, name the cases (`resets_left::reset_corner`), put them in the premise's antecedent, and prove the premise's old form from it in a private
  opaque spec: the lemmas after it stay as they are. The cases may be said of the lives without loss recovery's acts; then nothing of them has to be proved blind to those (one try, dearest lemma 6%, dev, seed 0).
  For a clause over the packets of a datagram: name the clause for one packet (`packets_left::packet_met`), its question and its answers, and go through the server's reasons one by one. A reason with no
  counterpart in the master is a corner or a finding on the statement: so MM-175 was found.

## From cl-recvfix
- **An induction over a run that needs a fact true at some views only** (`slots_sound` holds where a datagram's or a timer's unit starts): carry that fact backward from the view that has it (`early_home::settled_at`), not forward from the birth.
- **A corner that asks "what would a lawful client do here" may be a bug.** Two of the corners of `packets_left` were the server's: a datagram judged by the first packet that opened, not by its first (docs/rca/2026-12-27-first-that-opened.md).
  Write the history for each corner before its row.
- **An invariant that says "until X all is as at the start" goes in at the layer that has the field** (`quic::one_path`: until the handshake is complete there is one path), and the shell reads it at each view.

## A clause about where, not what

`master::stays_home` (every datagram of a life leaves from the address of its first act) in the order that worked: the exec check in the one fn that finds a path; the step relation (`path_of`, `shut_out`); the slot invariant (`addrs_apart`);
then the lives, by induction over the run in a module of its own (`stays.rs`), the blindness lemma, the lift, one conjunct of `accounts_proved`. The progress clause must give way at the same place (`takes_from`), or the server owes an answer it may not send;
and the critic lemmas that build an address from nothing then need it to share `local`. An exception that says "we never .." is such a clause not yet written: cite the lemma or prove one.

## From cl-audit
- **An "or" beside a predicate of several conjuncts lets go of all of them.** `cid_for || (theirs && only closes)` was meant for "not retired" and dropped "to one address" too (MM-191). Name each conjunct, and put the exception on the one it is for.
- **When a duty gets an excuse, look at the act of the same name.** The response was not owed after a stream error, but still allowed, and once sent it paid the reset off (MM-193).
- **A critic named after an old strict rule can prove a breach as a feature.** Read its `requires` for the case that the RFC's MUST covers: `gen_got(a) <= gen_sent(a)` had "the client never answered" in it (MM-190).
- **A limit in time starts at an event: ask that the event took place.**

## From cl-falsify
- **To find where a premise is false, look first where its neighbours have exceptions.** A proved clause that has `|| quits(..)`, `|| unproved(..)` or "of a life that `stays`" got it because a proof failed without it. Ask whether the clause of the statement that has no such exception is false of the same run.
- **"Not before three PTOs" says nothing of a server that never does it.** Beside every deadline proved as a lower bound, ask for the upper one, and run the client that is silent for ever. Two deadlines here receded as fast as the clock came (docs/rca/2026-12-26-idle-timeout-that-never-comes.md). For a deadline, prove also that waiting does not move it (`critic::acts::lemma_silence_moves_no_end`).
- **When the statement refuses the server, do not take the server for lawful.** Row mm-wake-backoff had the right history and blamed the statement; run it on, to the end, before you say who is wrong; and look at what quiche, quinn and ngtcp2 do with the same sentence.
- **A clause that asks "did it answer in time" needs the client that was not there to answer**: gone to another address, back again, or silent.
- **Search the rows and RCAs of the sibling branches first** (`git show origin/BRANCH:docs/carryovers.tsv`): seven of fourteen candidates were known or settled there.

## From cl-asleep
- **A `choose` in the statement needs its witness.** `goaways_in` had none before SETTINGS went out, so the excuse that read it held of anything. Write `if <witness exists> { choose } else { .. }` and prove the lemma that unfolds it.
- **A predicate under `forall` in a lemma's `ensures` whose body unfolds a `choose` or a recursive spec loops.** `lemma_turned_quiet` went to 150% with every fact hidden; `#[verifier::opaque]` on the predicate made it under 10%.

## From cl-debt
- **A row that says "the code lets it go" may be wrong about where.** Read the gate before the queue: quic drops a whole packet that would overflow a path's answers, unacknowledged, and
  `passed_over` already accepts it, so row mm-echo-cap needed no exception.
- **Narrowing `debt` or `able` breaks only critics, each for a missing premise.** Add the premise, then write the neighbour as its own `*_rejects` lemma from facts of the history
  (critic/silences.rs): before the deadline, with no draw, with no `Reply` act. A premise `!lapsed(..)` alone shows nothing to a reviewer.

## From cl-shake
- **"Sent until acknowledged" needs "sent" tied to the state.** That a lost byte goes again at once needs that no frame ever sent ends past the context's sent mark, or a byte lost is not told
  from one never sent. It is an invariant of the log against the mark (`crypto_below`), not of the records, which forget a lost packet. A duty can then be lifted for every byte sent
  before the question of the never-sent ones (held back by piece and range caps) is ruled on.

- An excuse in `able` that counts OTHER things (ten busy streams) can be circular: each of eleven excused by the ten others, nothing moving, asleep for ever. Each counted thing must rest on something that ends without the server (a byte in flight, the client's credit). Give the excuse a `_rejects` critic whose premises are facts of the run, never `!the_excuse`.

## From cl-closed
- **Narrow a premise by the cases the logs show, and hand over.** "A connection not open owes nothing" has a case for each way out of Open; the two that its own log shows (a close sent, the client's close taken)
  took one short module (`shut_owes`), and the premise now names only the rest.
- **From a view of the run to a whole life at its clock read**: `turn_lives::lemma_slot_ticks` gives the acts until then in the final lives, and `blind::lemma_same_at` of the `Tick`'s place gives those of the lives
  with recovery's acts. No induction.
- A new `mod` line in lib.rs inserted above a module takes that module's `#[cfg(verus_keep_ghost)]`: `cargo check` then fails in the module below.
## From cl-earlier
- **Before you make the server send less (none while one is out), find the duties that are judged later than the server decides.** `owes_left` asks at the wait whether a challenge is out; the server asked at the move. One that expires in
  between is owed and never sent (row mm-left-outlived), though no proof fails: the duty over those lives is not proved yet.

## From cl-recacts2: "not done for these before"
- A clause that bars judging the same things twice needs a fact of the run, not of the acts alone. Look for where the things are while they are being taken (here the front batch of recovery's queue, the only one with `next > 0`) and carry just that:
  what is taken was counted, and no judging since (`home_lasting::taken_new`). The act that judges then empties the place, so the fact costs nothing to keep there. What is still waiting is uncounted by `decided::agrees`, which the weave already has.

## From cl-newid
- **"Sent until acknowledged" by identity is not "sent until acknowledged" by the sender's count.** `set_held` lets a frame go once any packet with it was
  acknowledged; a count the server keeps of what waits (`retire_unacked`) may hold one again after that (queued anew by Retire Prior To). Where a clause
  excuses the server because of its own count, prove an invariant over that count (`waits_held`: each that waits is carried now), not over the frames' identity,
  and word the excuse by copies on their way (`flies_with`), which is what the count bounds.

## From cl-recacts3
- **A premise that holds "until a PTO" is usually an invariant of the lives that nobody carried.** `probes owed ⇒ some space unprobed` went in `home_run::home_slot` (between units), not in `home::sync` (between datagrams of the weave),
  and each kind of unit keeps it its own way (`probes.rs`, `home_rtt::lemma_quiet_roomed`): nothing sent, datagram by datagram, or at the PTO. A fact about where inside a poll recovery acts (eviction before the first send)
  is proved once on the run model and lifted along the transmit chain (`probes::lemma_chain_evicts`).

## From cl-witness4
- **A new conjunct of `accounts` goes in as one opaque predicate** (`born_turns`), with a helper for the critics that build a history. A bare
  `forall` over the events there ran five accepted histories over the cap.

## From cl-lift2-moves
- **What is proved of a wait from `at_rest` often holds at every clock read.** `view_sound` has `units::units_inv` at every view of the schedule: a connection that is not in the backlog has no `work_due`. So the facts of a wait (all fed, no
  request unanswered) are facts of each open connection not queued (`uses_rest`), and the premise shrinks with no statement changed.
- **Ask of each at-wait lemma what of `at_rest` it uses.** `resting::lemma_control_at` asked `used::idle` and used `pumped` alone, which holds at every view; so it serves queued connections at every clock read. `settled::clocked_ok` (flushed
  output) is of every clock read too, slept or not.

## From hs-clock
- **At a clock read that is no wait, loss recovery's queue may hold records**, one freed a turn. A lemma that asks `!rec_has_backlog` is of waits only. What holds beside a queue: a record in it that is not
  lost was acknowledged by a step (`crypt_kept::lemma_queue_acked`); while it holds a lost one nothing goes but a probe, so a duty to send is owed and not done there (row moves-lost-queue).
- **To lift an at-wait lemma to clock reads**, cut the run at the read (`resting::lemma_cut_home`, `uses_hs::lemma_polls_cut`) and take `settled::owes_none` from the clock's unit; the `home_*` lemmas then apply as they are.

## From cl-replyturn
- **A clause that counts from a clock read may be laxer than the order the acts already have.** A unit's reads come before its replies (`exact::said_acts`), so
  what the reads show binds the reply of the same turn. Before writing "no act says which came first", look at how `exact.rs` lists them. Then look for what our
  server does with the bytes behind what it answered: h3 answers some heads itself and drops the rest (`rfc_own_status`), which is the one narrow exception.
- **A premise on the application's answer is free at the glue.** A response goes to a request held, a held request can still be answered, and h3 takes no
  response to a stream in error (`quic::h3s_cuts::lemma_held_whole`); no new invariant was needed, only that `send_response` reads nothing more.

## From cl-asleep19
- **To learn whether a step relation can say more, say it and run its modules**: `shut_went` took "no later than three PTOs, and the PTO stays" with no new proof.
- **A building lemma lands with its caller.** proof-callers refuses one without, and the uncalled list only shrinks.
- `quick.sh` stops at its first target that fails; a `dev.sh` run beside it on a crate below can leave that target with no verdict. Run them one at a time.

## From cl-gonemoved2
- **"Given up, so taken" may be read of a promise.** A path holds a client's ID from when it is heard; "no unused ID is left" counted it as in use though nothing went
  under it, and the server closed silently (docs/rca/2026-12-30-reserved-id-counted-as-taken.md). Ask of each "taken" whether the thing was used or only set aside.
- **One `quick.sh` at a time, or each with its own `QUICK_OUT`.** Two at once on one target gave failures with no error ("0 checks replayed, 0 new"): run seeds in one
  script, in turn. A submodule is named `CRATE/conn::cids`; `conn/cids` reads as a function.
## From cl-shutrest2
- **"Nothing of ours went between the datagram and its reading" is one induction over the run**, once the units that read a kept datagram are named: a pump opens 1-RTT packets alone (`qs_late::late`, an ensures of
  `pump_step`), so an Initial is read where it came (`shell::dgram_order`). Look for such a fact in a step relation before an order is put into a statement as a condition.
- **A contract that says "of every entry but the last"** was short of one lemma of the connection, not of server code: add the pair of states that the step which adds the last one leaves (`held::shut_proved`), and the invariant takes it in.
- **A lemma that only closes a claim made by reading** has no caller, and `proof-uncalled.txt` is full: export it as an `ensures` of the entry lemma whose area it is (`gone_lift::lemma_lift_kept`, `gone_later`).
- **A conjunct of an excuse is not proved needed because its proof once had it.** Three `closed_*` arms asked `!(token_came && !was_reset)`; all verified without
  it (cl-shutrest2). Before a row about what an excuse lets go, take the conjunct out and run the modules.
- **An arm asks more of the acts than the lemma below needs.** `closed_at_birth` asked no ACK because `born_rtt::lemma_born_first` did, which used only
  that there was no PATH_RESPONSE, while a sibling lemma already allowed ACKs. Read what each premise is used for.
## From cl-recpaths16: a joined induction over the run
- **Write the composed step first, the one unproved case a `requires` of the internal lemmas with a name of its own** (`settled_joined::dg_moved_fine`): it shows that the
  invariant closes before the last case costs anything. It is no premise of the theorem until something public calls it, and nothing may.
- **A per-unit lemma of one fact of one path: first split on what needs no case** (the new path usable; its time over), then per kind show only "the active path's id kept
  and the old one's time not over" (`settled_due::lemma_due_active`). Five kinds of unit then take a few lines each.
- **A fact of the active path that a state does not show can often come from a packet**: a wait that is over is answered by a later packet from the address (`came_from`).

