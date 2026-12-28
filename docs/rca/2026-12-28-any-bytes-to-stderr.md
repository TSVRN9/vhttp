# Any bytes could go to standard error, secrets included (C6)

**Defect.** Three holes, one statement. `turn_call` allowed `Write { fd: 2, d }` with any `d`, so `served` held of a server that writes its keys to standard error every turn. `not_served` said that the last call writes to
descriptor 2, not what. And for a refusal of the arguments `allowed_start_err` says nothing of the calls made, so any calls, writes too, could stand between the arguments and the line. `Io::log` had a `turned`
that allowed all this and no caller. The program did none of it: `refusal_line` had no `ensures`.

**Escape.** "Output only: no verified state reads what the OS does with it, so the theorem does not mention it" (the comment of `Io::log`). That is the reason an input may be left out, not an output.

**Class.** C6: an output that the statement lets by because the server does not depend on it. The outputs are the calls that carry bytes out: `Send` (`tallies`, `master`), `Write` (here), `Bind` and `Open` (exact in `started` and `unmade`).

**Fix.** `Io::log` is gone and `turn_call` has no `Write`. `not_served` says the last call is `line_call(refusal_text(e, argv))`, that wrong arguments are followed by nothing but the line, and that the loader's refusal comes after draws alone
(`drew_only`). `refusal_text` is a spec: fixed text, the errno in decimal, the file's name as the operator gave it; `refusal_line` ensures it. The two other lines are fixed texts of `cut_off`. `Turns::refuse` takes the
`Turns`, so no call follows the line.

**Catch.** `host::lemma_served_rejects`: a log with a write in it is of no process that served. `host::lemma_not_served_rejects`: arguments that miss their grammar give the usage line and nothing else.
`host::lemma_cut_off_rejects_text`: no line but the two fixed ones.

**Evidence.** Each lemma is false of the statements before the fix: `turn_call(Call::Write { fd: 2, d }, sock)` was true of every `d`.
