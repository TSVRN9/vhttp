#!/bin/sh
set -eu
set -o pipefail
# static-interop.sh SERVER..: starts each SERVER binary (the static executable of scripts/static-build.sh, the std build)
# on loopback, IPv4 and IPv6, and runs tools/h3-load.py against it: every response must be the same. H3_PYTHON names a
# Python that has aioquic (pip install aioquic). Prints a line per run with the server's peak resident memory.
root=$(cd "$(dirname "$0")/.." && pwd)
py=${H3_PYTHON:-python3}
data=$root/crates/os/tests/data
[ $# -gt 0 ] || { echo "static-interop: usage: static-interop.sh SERVER.." >&2; exit 1; }
"$py" -c 'import aioquic' || { echo "static-interop: $py has no aioquic" >&2; exit 1; }
port=${H3_PORT:-4483}
pid=
trap '[ -z "$pid" ] || kill "$pid" 2> /dev/null || true' EXIT
for b in "$@"; do
    [ -x "$b" ] || { echo "static-interop: no executable $b" >&2; exit 1; }
done
for b in "$@"; do
    for host in 127.0.0.1 ::1; do
        if [ "$host" = ::1 ] && [ ! -s /proc/net/if_inet6 ]; then echo "static-interop: $b ::1 skipped (no IPv6 here)"; continue; fi
        case $host in *:*) at="[$host]:$port" ;; *) at="$host:$port" ;; esac
        "$b" --cert "$data/cert.pem" --key "$data/key.pem" "$at" 2> /dev/null &
        pid=$!
        # conns, requests on each, at once: the client resends its first flight, so the server's start needs no wait
        "$py" "$root/tools/h3-load.py" "$host" "$port" "${H3_CONNS:-100}" "${H3_REQS:-20}" "${H3_WORKERS:-8}"
        kill -0 "$pid" || { echo "static-interop: $b exited" >&2; exit 1; }
        echo "static-interop: $b $host ok, $(sed -n 's/^VmHWM:[[:space:]]*//p' "/proc/$pid/status") peak"
        kill "$pid"
        wait "$pid" 2> /dev/null || true
        pid=
        port=$((port + 1))
    done
done
