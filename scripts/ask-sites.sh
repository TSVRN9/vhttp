#!/bin/bash --posix
set -eu
set -o pipefail
# ask-sites.sh [ROOT]: every step that may allocate, in an exec fn whose ensures speaks of the bytes asked of the allocator, reports
# them to the Budget (tools/ask_sites.py; docs/areas/cl-membound2.md, row mem-ask-sites). An unproved script: it carries no guarantee.
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
exec python3 -I "$(cd "$(dirname "$0")/../tools" && pwd)/ask_sites.py" "$root"
