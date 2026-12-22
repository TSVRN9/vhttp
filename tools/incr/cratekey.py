"""cratekey.py ROOT CRATE..: for each crate a line `CRATE KEY`, where KEY is the sha256 of all that a whole-crate Verus run of it reads:
its own sources, the declarations of the workspace crates it builds on, their manifests, the lock file, the toolchain and Verus pins and
the feature table. If a crate passed under a key, its next run under that key sends Z3 the same text, so a development
check may skip it, front end and all; the batch gate and the run of record (scripts/verify.sh) do not.

A crate's own files count by their tokens: a comment or a moved line leaves the key. A dependency's exec and proof fn bodies
are left out (tools/incr/affected.py's `item`): Verus checks a crate against its dependencies' declarations (`cargo verus focus` does not
verify them), and rustc's types come from the same. Kept: spec and const fn bodies, bodies that hold an impl or a macro, an `impl Trait` result's
body, and anything not plainly a fn body. Unlike affected.py this guesses nothing about names: any changed declaration is a new key."""
import hashlib
import importlib.util
import json
import os
import subprocess
import sys

spec = importlib.util.spec_from_file_location('affected', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'affected.py'))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
PINS = ('Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', '.cargo/config.toml', 'tools/verus-pin.txt', 'tools/verus-features.txt')


def declared(t, a, b, out):
    """T[A:B] without the exec and proof fn bodies"""
    while a < b:
        e, head, _, kind, body = A.item(t, a)
        if body:
            out += head + [str(kind), '{']
            declared(t, body[0], body[1], out)
            out.append('}')
        elif kind == 'fn' or e <= a:
            out += head or t[a:a + 1]
        else:
            out += t[a:e]
        a = max(e, a + 1)
    return out


def main():
    root, crates = sys.argv[1], sys.argv[2:]
    meta = json.loads(subprocess.run(['cargo', 'metadata', '--no-deps', '--locked', '--format-version', '1'], cwd=root, check=True, stdout=subprocess.PIPE).stdout)
    deps = {p['name']: {d['name'] for d in p['dependencies'] if d.get('path') and d['kind'] != 'dev'} for p in meta['packages']}
    files = {c: [] for c in deps}
    for p in sorted(A.git(root, 'ls-files', '--cached', '--others', '--exclude-standard', 'crates').split('\n')):
        w = p.split('/')
        if len(w) > 2 and w[1] in files and w[2] in ('src', 'Cargo.toml', 'build.rs') and os.path.isfile(root + '/' + p):
            files[w[1]].append(p)
    memo = {}

    def read(p):
        with open(root + '/' + p, 'rb') as f:
            return f.read()

    def part(c, own):
        """the digest of crate C's files, whole or declarations only"""
        if (c, own) not in memo:
            h = hashlib.sha256()
            for p in files[c]:
                b = read(p)
                if p.endswith('.rs'):
                    t = A.tokens(b.decode())
                    b = '\n'.join(t if own else declared(t, 0, len(t), [])).encode()
                h.update(('%s %d\n' % (p, len(b))).encode() + b)
            memo[c, own] = h.hexdigest()
        return memo[c, own]

    def below(c):
        return set().union(*({d} | below(d) for d in deps[c]))
    for c in crates:
        h = hashlib.sha256(b'cratekey 1\n')
        for p in PINS:
            h.update(('%s\n' % p).encode() + hashlib.sha256(read(p) if os.path.isfile(root + '/' + p) else b'none').digest())
        h.update(part(c, True).encode())
        for d in sorted(below(c)):
            h.update(('\n%s %s' % (d, part(d, False))).encode())
        print(c, h.hexdigest())


main()
