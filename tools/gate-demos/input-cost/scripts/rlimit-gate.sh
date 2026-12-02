#!/bin/sh
set -eu
set -o pipefail
# The input-cost fixture's stand-in for scripts/rlimit-gate.sh: tools/input_cost.py reads only its `order` and
# `ungated` lines (the crates verify.sh runs Verus on: fx_lib "verified", the shell fx_shell never). Not run.
order="fx_lib fx_shell"
ungated=fx_shell
echo "fixture stand-in: $order (ungated: $ungated)"
