#!/bin/bash --posix
set -eu
set -o pipefail
# conflict-markers.sh [ROOT]: the old name of the conflict-marker gate (C21), now one check of the verified scripts/textgate.sh, which this runs whole.
exec "$(dirname "$0")/textgate.sh" "$@"
