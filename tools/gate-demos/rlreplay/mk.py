# mk.py LOGS JSON BASE: what a seed-0 Verus run of a tiny h3 leaves for tools/rlreplay.py: LOGS/<name>.smt2 and
# .smt_transcript (answered by the z3 beside this file) and JSON, its results object (BASE's versions). Module conn has a
# spec fn's termination check, a fn with a loop (two spans) and two fns that print one name; the root module has a
# bit-vector query; spec has nothing to check.
import json
import os
import subprocess
import sys

logs, out, base = sys.argv[1:]
SEED = '(set-option :smt.random_seed 0)\n'
CHECK = '(get-info :all-statistics)\n%s(get-info :all-statistics)\n(get-info :version)\n(set-option :rlimit 12000000)\n(check-sat)\n' \
        '(set-option :rlimit 0)\n(get-info :all-statistics)\n'


def fn(kind, name, line, size):
    body = CHECK % ''.join('(declare-const x%d Int)\n' % i for i in range(size))
    return ';; %s %s\n;; crates/h3/src/conn.rs:%d:1: %d:9 (#0)\n(push)\n%s(pop)\n\n' % (kind, name, line, line, body.replace('(d', ' ;; why\n (d', 1))


MOD = ";; MODULE 'module %s'\n(declare-sort S 0)\n\n"
files = {
    'conn': SEED + MOD % 'conn' + ';; Function-Axioms h3::conn::zero\n' + fn('Spec-Termination', 'h3::conn::depth', 10, 1)
    + ';; Function-Axioms h3::conn::depth\n(declare-sort D 0)\n' + fn('Function-Def', 'h3::conn::walk', 20, 2)
    + fn('Function-Def', 'h3::conn::walk', 25, 3) + fn('Function-Def', 'h3::conn::View::len', 30, 4) + fn('Function-Def', 'h3::conn::View::len', 40, 5),
    'bits__and': SEED + MOD.replace('module %s', 'root module') + ';; Function-Def h3::bits::and\n;; crates/h3/src/lib.rs:5:1: 5:9 (#0)\n\n' + CHECK % '(declare-const c Int)\n',
    'spec': SEED + MOD % 'spec',
}
rows = {'conn': [('h3::conn::depth', 1), ('h3::conn::walk', 2), ('h3::conn::View::len', 1), ('h3::conn::View::len', 1)], '': [('h3::bits::and', 1)]}
for name, text in files.items():
    open('%s/%s.smt2' % (logs, name), 'w').write(text)
    code = [l.strip() for l in text.split('\n') if l.strip() and not l.strip().startswith(';')]
    tr, q = '', []
    while '(check-sat)' in code:  # one query per answer; the text after the last answer is never sent
        i = next(i for i, l in enumerate(code) if l.startswith('(get-info') or l == '(check-sat)')
        q, code = q + [code[:i + 1]], code[i + 1:]
    if q:
        i = code.index('(get-info :all-statistics)')
        q, code = q + [code[:i + 1]], code[i + 1:]
    env = {k: v for k, v in os.environ.items() if k != 'STUB'}
    r = subprocess.run([os.path.dirname(os.path.abspath(__file__)) + '/z3'], input='\n'.join(l for x in q for l in x),
                       stdout=subprocess.PIPE, text=True, check=True, env=env).stdout.replace('\n :', ' :').splitlines()
    assert len(r) == len(q)
    for x, a in zip(q, r):
        tr += ';;;>>> QUERY\n%s\n;;;<<<\n\n;;;>>> RESPONSE\n%s\n;;;<<<\n\n' % ('\n'.join(x), a)
    open('%s/%s.smt_transcript' % (logs, name), 'w').write(tr)
o = json.load(open(base))
# the stand-in's cost of a check: 1000 and 10 for each of the version, rlimit, check-sat, rlimit and statistics lines
o['verification-results'].update(verified=6, errors=0)
o['times-ms']['smt']['smt-run-module-times'] = [
    {'module': m, 'function-breakdown': [{'function': f, 'rlimit': 1050 * k, 'success': True} for f, k in r]} for m, r in rows.items()]
json.dump(o, open(out, 'w'))
