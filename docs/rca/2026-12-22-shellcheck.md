# ShellCheck over scripts/ and tools/

ShellCheck 0.11.0 reported 107 findings of every severity in the 37 scripts (38 were SC3040, `pipefail` under `#!/bin/sh`). The
real bugs, all of class C4 (gate fail-open):

- **Defect 1, the shell**: every script asked `/bin/sh` for `set -o pipefail`, which POSIX sh does not define. dash 0.5.12 stops at that
  line, so nothing passed wrongly there, but no gate could run; a shell that ignored the line would pass on a failed early pipe stage.
  The obvious replacement, `#!/bin/bash`, is worse: outside POSIX mode bash drops `set -e` inside `$(..)`, so `x=$(false; echo ok)`
  passes, and a script sources `$BASH_ENV`. Fix: `#!/bin/bash --posix`, which is what `/bin/sh` already is where it links to bash.
- **Defect 2, a list read in `for x in $(cmd)`**: `deps-gate.sh` (the crates tools/deps-allow.txt names) and `test-gate.sh` (those
  tools/test-floor.txt names) lost the exit code of `cut` and `awk`: a failure gave an empty list and the stale-line check passed. Three loops
  in gate-demos.sh did the same. Fix: assign the list first, and fail there.
- **Defect 3, `grep .. || true`**: `verus-features.sh --check` read grep's exit 2 (no readable script) as no finding, the class of
  `2026-11-07-grep-exit-2.md`. Fix: one awk whose failure fails the check. ShellCheck does not report this one; it was found on a flagged line.
- **Defect 4, a file read and appended to in one pipeline**: three gate-demos (two ct-structure ones and carryovers' duplicate id) could read
  their own output, and so plant something else than they name. Fix: read first, then append.

- **Escape**: `lint-scripts.sh` checked that the `set` lines were there, not which shell read them, and ShellCheck was proposed in
  `catalog.md` (C4) but not installed.
- **Class**: C4.
- **Catch**: `scripts/lint-scripts.sh` (quick.sh, verify.sh) requires that first line and runs the ShellCheck that
  `tools/shellcheck-pin.txt` names, at every severity; a missing or different one fails. `$SHELLCHECK_OPTS` and `.shellcheckrc` are not read, and
  a `disable=` needs a reason and covers one command. It is a script because no proof sees shell code. Limit: ShellCheck's SC2013
  sees Defect 2 only for file readers such as `cut` and `awk`, and nothing here sees Defect 3 in general.
- **Evidence**: gate-demos.sh runs every script's own prologue before `false | cat` and before `x=$(false; echo masked)`, and each must
  stop (with `#!/bin/bash` the second passes); the demos "lint-scripts: an unquoted expansion", "another ShellCheck version", "no ShellCheck",
  "a finding SHELLCHECK_OPTS excludes" and the directive ones; `verus-features.sh --check` on a root without scripts exited 0 and now exits 1.
