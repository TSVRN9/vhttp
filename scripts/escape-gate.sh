#!/bin/bash --posix
set -eu
set -o pipefail
# escape-gate.sh [ROOT]: the old name of the escape gate, now one check of the verified scripts/textgate.sh, which this runs whole.
exec "$(dirname "$0")/textgate.sh" "$@"
