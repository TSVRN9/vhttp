# The theorem spoke of a process that had ended (wr-no-end)

- **Defect**: in the statement. `host::program` had postconditions alone: `served` for exit code 0, `not_served` for 1. A server that never returns, or is killed, has no exit code, so of the usual life of a server nothing was said at the top.
- **Escape**: `shell::run`'s loop did hold the facts at the end of every turn, and `host::served`'s comment said so. A loop invariant is seen by nobody outside the proof, and `exec_allows_no_decreases_clause` makes each `ensures` of `run` one about a return that need not come.
- **Class**: C6, an `ensures` of a fn that need not return. Its content has to be a `requires` of a call the fn makes on its way.
- **Fix**: `crates/shell/src/course.rs`. `Turns::wait_on_course` requires `on_course`: every call before it, with its results, is what a history lists that `server_ok`, `turns_fair` and `mastered` hold of. `Turns::send_underway` requires `underway`: that held at the end of the last turn, and the calls since
  are the front of one turn (at most one datagram taken, one clock read, one draw, at most `most_sent()` datagrams). Both go up through `Io::recv` and `Io::send`, the units and `Server::turn` and `part` to `run`, which `program` calls on a server just booted; `program` itself has no `requires`.
- **Catch**: Verus: no code can wait or send through `Turns` without the proof, and `Sys` is reached in a turn by no other way. `course::lemma_undrawn_rejects`, `course::lemma_two_turns_rejects`, `course::lemma_turn_front_rejects`.
- **Statement**: `course::on_course`, `course::underway`.
- **Sweep**: `run` is the only exec fn of the shipped server without a `decreases` (E9, `ctmir::e9::attrs_ok`), so the only one whose `ensures` may never come due.
- **Left**: the datagrams of the turn in progress are judged at its end (row wr-turn-in-progress).
