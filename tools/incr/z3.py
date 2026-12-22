#!/usr/bin/env -S python3 -I
"""z3.py: a Z3 stand-in that replays recorded answers (docs/design/incremental-verification.md). Used as VERUS_Z3_PATH by the
development loop and the batch gates; scripts/verify.sh never uses it, and nothing in TRUSTED.md may rest on it.

Verus writes SMT text to `z3 -smt2 -in` and reads each answer up to the line an `(echo "<<DONE>>")` prints; tools/rlreplay.py
writes one whole text and closes it. So the input is a list of pieces, each ending in that echo or at the end of the input.
A piece's key is the sha256 of who answers (the Z3 binary's and its libraries' contents, the arguments) and of EVERY
byte sent to this process so far, that piece included. The seed and the rlimit are lines of that text, so another seed, another
limit, or one changed byte in or before a query is another key. A key with a recorded answer gets it. At the first one without, the
real Z3 is started, is sent everything from the beginning, must give the recorded answers again up to there, and from then on
answers itself. Nothing is taken from a query that merely looks alike.
Recorded: only a piece all of whose answers are `unsat`, statistics or the version, with none of another kind before it in the
process, read whole. So a failure is always Z3's own, with its diagnostics, and an interrupted run leaves nothing.

INCR_DIR   the cache's directory (required): answers.db, whose rows carry the day they were last used (`z3.py --prune DAYS`, run by
           tools/incr/incr.sh, drops those not used for DAYS)
INCR_LOG   a file that gets one line per process: `replayed N asked M again R`, in checks (R of the N were
           put to Z3 again, to bring it to the first new query), or `MISMATCH ..`
INCR_Z3    the real Z3 (required; never this file)
Anything wrong with the cache (missing, locked, damaged) means that Z3 is asked."""
import hashlib
import os
import re
import sqlite3
import subprocess
import sys
import threading
import time
import zlib

DONE = b'(echo "<<DONE>>")'
STAT = re.compile(rb'\((?::[a-z][a-z0-9_-]*\s+[0-9.]+\s*)+\)')
GOOD = re.compile(rb'(?:\s|"?<<DONE>>"?|unsat\b|\(:version "[^"]*"\)|' + STAT.pattern + rb')*')
ASKS = re.compile(rb'\(\s*(?:check-sat|get-|eval|echo)')
COUNT = re.compile(rb':rlimit-count\s+(\d+)')
FORMAT = b'incr 1\n'  # change it when what is stored, or what a key covers, changes


def stat(p):
    s = os.stat(p)
    return '%s %d %d %d %d %d' % (p, s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)


def content(p):
    with open(p, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def same(answer):
    """what two runs of one text must agree on: all but the memory statistics"""
    return STAT.sub(lambda m: b'(rlimit %s)' % b' '.join(COUNT.findall(m[0])), answer)


def seal(key, answer):
    return hashlib.sha256(key + answer).digest()


class Store:
    """answers.db; every error turns it off"""

    def __init__(self, d):
        self.db, self.new, self.old, self.day = None, [], [], int(time.time()) // 86400
        try:
            os.makedirs(d, exist_ok=True)
            self.db = sqlite3.connect(d + '/answers.db', timeout=60, isolation_level=None)
            self.db.execute('pragma journal_mode=wal')
            self.db.execute('pragma synchronous=normal')
            self.db.execute('create table if not exists answer (key blob primary key, answer blob, seal blob, day integer) without rowid')
            self.db.execute('create table if not exists solver (stats text primary key, id text) without rowid')
        except (sqlite3.Error, OSError):
            self.db = None

    def one(self, q, *a):
        try:
            return self.db and self.db.execute(q, a).fetchone()
        except sqlite3.Error:
            self.db = None

    def get(self, key):
        r = self.one('select answer, seal, day from answer where key = ?', key)
        if not r or seal(key, r[0]) != r[1]:
            return None
        if r[2] != self.day:
            self.old.append((self.day, key))
        return zlib.decompress(r[0])

    def put(self, key, answer):
        z = zlib.compress(answer, 1)
        self.new.append((key, z, seal(key, z), self.day))

    def close(self, bad):
        self.write('insert or replace into answer values (?, ?, ?, ?)', self.new)
        self.write('update answer set day = ? where key = ?', self.old)
        self.write('delete from answer where key = ?', [(k,) for k in bad])

    def solver(self, z3):
        """the contents of z3 and of the libraries it loads; read again whenever one of their stats changes"""
        ldd = subprocess.run(['ldd', z3], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout
        fs = [z3] + sorted(set(re.findall(r'(/\S+) \(0x', ldd)))
        stats = '\n'.join(map(stat, fs))
        r = self.one('select id from solver where stats = ?', stats)
        if r:
            return r[0]
        i = ' '.join(map(content, fs))
        self.write('insert or replace into solver values (?, ?)', [(stats, i)])
        return i

    def write(self, q, rows):
        try:
            if self.db and rows:
                self.db.execute('begin immediate')
                self.db.executemany(q, rows)
                self.db.execute('commit')
        except sqlite3.Error:
            self.db = None


class Solver:
    """the real Z3: `ask` sends one piece and reads its answer, `end` closes its input and reads the rest"""

    def __init__(self, z3, args):
        self.p = subprocess.Popen([z3] + args, stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def send(self, piece, close=False):
        def go():
            try:
                self.p.stdin.write(piece)
                self.p.stdin.flush()
                if close:
                    self.p.stdin.close()
            except (BrokenPipeError, ValueError):
                pass
        t = threading.Thread(target=go, daemon=True)  # Z3 may print more than a pipe holds before it has read the piece
        t.start()
        return t

    def ask(self, piece, each):
        """the answer, each line also given to EACH as it comes; and whether it is whole"""
        t, out = self.send(piece), []
        for l in iter(self.p.stdout.readline, b''):
            out.append(l)
            each(l)
            if l.strip() in (b'<<DONE>>', b'"<<DONE>>"'):
                t.join()
                return b''.join(out), True
        return b''.join(out), False

    def end(self, piece, each):
        self.send(piece, True)
        out = []
        for l in iter(self.p.stdout.readline, b''):
            out.append(l)
            each(l)
        return b''.join(out), self.p.wait()


def out(b):
    sys.stdout.buffer.write(b)
    sys.stdout.buffer.flush()


def quiet(_):
    pass


def pieces(f):
    """(piece, True) for each up to an echo of <<DONE>>, then (rest, False)"""
    buf = []
    for l in f:
        buf.append(l)
        if l.strip() == DONE:
            yield b''.join(buf), True
            buf = []
    yield b''.join(buf), False


def prune(days):
    st = Store(os.environ['INCR_DIR'])
    st.write('delete from answer where day < ?', [(st.day - days,)])


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--prune':
        return prune(int(sys.argv[2]))
    z3, d, args = os.environ['INCR_Z3'], os.environ['INCR_DIR'], sys.argv[1:]
    if os.path.realpath(z3) == os.path.realpath(__file__):
        sys.exit('incr/z3.py: INCR_Z3 is this file')
    for v in ('LD_LIBRARY_PATH', 'LD_PRELOAD'):  # cargo's and quick.sh's: Z3 loads the same libraries whoever starts it
        os.environ.pop(v, None)
    if args != ['-smt2', '-in']:
        os.execv(z3, [z3] + args)
    st = Store(d)
    h = hashlib.sha256(FORMAT + ('%s\n%r\n' % (st.solver(z3), args)).encode())
    solver, sent, clean, rc, hits, asked, again, bad = None, [], True, 0, 0, 0, 0, []

    def start():
        """Z3, brought to where the replayed answers stopped; it must give them again"""
        nonlocal clean, again
        s = Solver(z3, args)
        again = hits
        for k, p, a in sent:
            b, whole = s.ask(p, quiet)
            if not whole or same(b) != same(a):
                bad.append(k)
                clean = False
        return s

    for piece, more in pieces(sys.stdin.buffer):
        h.update(piece)
        n = piece.count(b'(check-sat)')
        key = hashlib.sha256(h.digest() + (b'ask' if more else b'end')).digest()
        if not more and sent and not solver and not ASKS.search(piece):
            break  # what follows the last question asks nothing
        a = None if solver else st.get(key)
        if a is not None:
            hits += n
            out(a)
            sent.append((key, piece, a))
            continue
        solver = solver or start()
        asked += n
        if more:
            a, whole = solver.ask(piece, out)
        else:
            a, rc = solver.end(piece, out)
            whole = rc == 0
        clean = clean and whole and GOOD.fullmatch(a) is not None
        if clean and a:
            st.put(key, a)
    st.close(bad)
    if 'INCR_LOG' in os.environ:
        with open(os.environ['INCR_LOG'], 'a') as f:
            f.write('MISMATCH %d replayed answers were not given again\n' % len(bad) if bad else 'replayed %d asked %d again %d\n' % (hits, asked, again))
    sys.exit(rc if rc >= 0 else 1)


main()
