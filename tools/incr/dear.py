"""dear.py --logs DIR --run FILE --crate NAME --z3 PATH --ceilings FILE --pin FILE [--mods FILE] [--from N] [--seeds N]: scripts/ready.sh's
look at proof fragility, for its few minutes only: it is no seed gate (scripts/rlimit-seeds.sh is, at the batch) and vouches
for nothing. FILE is a seed-0 Verus run of crate NAME (whole or some modules), in which every fn must be proved within its
ceiling or 8,000,000; DIR its `--log smt --log smt-transcript` files. Every Z3 process whose
text holds a fn of at least N rlimit (default 4,000,000) is run again under seeds 1..4, that text with only the seed line
changed (tools/rlreplay.py's reader), and each fn in it must still be proved, within its ceiling or 8,000,000. PATH is
tools/incr/z3.py, so a text that passed before is answered from the cache: what costs is what changed. With --mods, only the
modules listed in that file are looked at (ready.sh gives the changed ones when the cache is cold, and says so)."""
import argparse
import collections
import concurrent.futures
import glob
import importlib.util
import os
import sys

spec = importlib.util.spec_from_file_location('rlreplay', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'rlreplay.py'))
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)


def main():
    ap = argparse.ArgumentParser()
    for o in ('--logs', '--run', '--crate', '--z3', '--ceilings', '--pin'):
        ap.add_argument(o, required=True)
    ap.add_argument('--mods')
    ap.add_argument('--from', type=int, default=4000000, dest='least')
    ap.add_argument('--seeds', type=int, default=5)
    a = ap.parse_args()
    cap = {}
    for l in open(a.ceilings):
        w = l.split()
        if len(w) == 3 and w[0] == a.crate:
            cap[w[1]] = int(w[2])
    mods = set(open(a.mods).read().split()) if a.mods else None
    o = R.results(a.run)
    v, rows = o['verification-results'], R.rows(o)
    if not (v['success'] is True and v['errors'] == 0 and v['encountered-error'] is False and v['encountered-vir-error'] is False):
        sys.exit('dear: seed 0: run not clean: %s' % v)
    bad = ['%s takes %d under seed 0, over its %d' % (k[1], max(r), cap.get(k[1], 8000000)) for k, r in rows.items() if max(r) > cap.get(k[1], 8000000)]
    dear = {k for k, r in rows.items() if max(r) >= a.least and (mods is None or any((k[0] or '-').startswith(m) for m in mods))}
    pin = dict(l.split(' ', 1) for l in open(a.pin).read().splitlines())
    if any(o['verus'][k] != pin[k] for k in ('version', 'commit')):
        sys.exit('dear: seed 0: Verus is %s, not the pinned %s' % (o['verus']['version'], pin['version']))
    todo, seen = {}, collections.Counter()
    for p in glob.glob(glob.escape(a.logs) + '/*.smt_transcript'):
        raw = open(p, 'rb').read()
        if raw:
            named = R.names(open(p[:-len('_transcript')] + '2').read(), R.split(raw, p)[0], p)
            seen.update(n[:2] for n in named)
            if any(n[:2] in dear for n in named):
                todo[p] = raw, named
    if sum(seen.values()) != v['verified'] or not set(rows) <= set(seen):
        sys.exit('dear: seed 0: %d checks in the logs, Verus counts %d verified' % (sum(seen.values()), v['verified']))
    ex = concurrent.futures.ThreadPoolExecutor(len(os.sched_getaffinity(0)))
    runs = {ex.submit(R.run, a.z3, raw, s, 'seed %d: %s' % (s, os.path.basename(p))): (named, s)
            for p, (raw, named) in todo.items() for s in range(1, a.seeds)}
    for f in concurrent.futures.as_completed(runs):
        (named, s), d = runs[f], f.result()
        if isinstance(d, str):
            bad.append('%s (its fns: %s)' % (d, ' '.join(sorted({n[1] for n in named})[:4])))
            continue
        t = collections.Counter()
        for n, x in zip(named, d, strict=True):
            t[n] += x
        bad += ['%s takes %d under seed %d, over its %d' % (n[1], x, s, cap.get(n[1], 8000000))
                for n, x in t.items() if x > cap.get(n[1], 8000000)]
    for b in sorted(bad):
        print('dear: ' + b)
    print('dear: %s: %d proved, %d fns from %d up, %d Z3 texts under %d more seeds: %s'
          % (a.crate, v['verified'], len(dear), a.least, len(todo), a.seeds - 1, '%d bad' % len(bad) if bad else 'ok'))
    sys.exit(1 if bad else 0)


try:
    main()
except R.Refuse as e:
    sys.exit('dear: %s' % e)
