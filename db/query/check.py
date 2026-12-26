"""check.py N DIR: judges the N seed runs check.sh left in DIR."""
import json
import sys

n, d = int(sys.argv[1]), sys.argv[2]
bad, worst, counts = False, {}, set()
for i in range(n):
    log = open(f"{d}/seed-{i}.log").read()
    try:
        o = json.loads(open(f"{d}/seed-{i}.json").read())
    except ValueError:
        print(log[-12000:])
        sys.exit(f"seed {i}: no results")
    r = o["verification-results"]
    counts.add((r.get("verified"), r.get("errors")))
    if not r.get("success") or r.get("errors") or "Verus failed" in log:
        bad = True
        print(f"seed {i}: FAILED {r}\n{log[-12000:]}")
    for m in o["times-ms"].get("smt", {}).get("smt-run-module-times", []):
        for f in m["function-breakdown"]:
            k = f["function"]
            if f["rlimit"] > worst.get(k, (0, 0))[0]:
                worst[k] = (f["rlimit"], i)
top = sorted(worst.items(), key=lambda x: -x[1][0])[:5]
for k, (r, i) in top:
    print(f"{r:>9} {k} (seed {i})")
over = [k for k, (r, _) in worst.items() if r > 8_000_000]
print(f"db-query: {n} seed(s), (verified, errors) {sorted(counts, key=str)}, {len(over)} above 8,000,000, {'FAILED' if bad or over or not worst else 'ok'}")
sys.exit(bool(bad or over or not worst))
