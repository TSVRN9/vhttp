#!/usr/bin/env python3
"""Compares the semantics with SQLite's on random statements: sqlite_diff.py SHELL [SEED [COUNT]].

SHELL is the built `examples/shell`. The executor is proved equal to `sem::sem`, so a difference here is one between the
specification and SQLite. Where ours is stricter by design (types, division by zero, NULL order, unordered results) the
generator stays clear of the difference or the comparison allows for it."""
import random
import re
import sqlite3
import subprocess
import sys

shell, seed, count = sys.argv[1], int((sys.argv[2:] or ["0"])[0]), int((sys.argv[3:] or ["3000"])[0])
rnd = random.Random(seed)
COLS = {"t": ["a", "b", "c"], "u": ["a", "d"], "v": ["a", "d", "c"]}  # c is TEXT, the rest INT


TEXTS = ["", "a", "ab", "b", "c", "A", "\u00e9a"]
# entries longer than a key: they agree up to the cut (`slots::CUT`) or differ near it
LONG = ["b" * n + t for n in (225, 232, 600) for t in ("", "a", "b", "c")]


def text():
    return rnd.choice(TEXTS if rnd.random() < 0.8 else LONG)


def source(depth):
    """FROM and WHERE of a subquery, and its INT and TEXT columns."""
    t = rnd.choice("tuv")
    ints, texts = [c for c in COLS[t] if c != "c"], [c for c in COLS[t] if c == "c"]
    return f"FROM {t}{f' WHERE {cond(ints, texts, max(depth - 1, 0))}' if rnd.random() < 0.7 else ''}", ints, texts


def one_value(depth):
    """A subquery of one row: SQLite takes the first of several, which is an error here."""
    f, ints, _ = source(depth)
    if rnd.random() < 0.5:
        return f"(SELECT {rnd.choice(['MAX', 'MIN', 'SUM', 'COUNT'])}({rnd.choice(ints)}) {f})"
    return f"(SELECT {num(ints, 1)} {f} ORDER BY a LIMIT 1)"


def linked(cols, depth, tables="tuv"):
    """FROM and WHERE of a subquery that uses the columns `cols` around it, all with their table's name."""
    t = rnd.choice(tables)
    inner = [f"i{depth}.{c}" for c in COLS[t] if c != "c"]
    more = f" AND {cond(inner + cols, [f'i{depth}.c'] if 'c' in COLS[t] else [], max(depth, 0))}" if rnd.random() < 0.4 else ""
    return f"FROM {t} i{depth} WHERE {rnd.choice(inner)} {rnd.choice(['=', '=', '=', '<'])} {rnd.choice(cols)}{more}", inner


def one_linked(cols, depth, tables="tuv"):
    f, inner = linked(cols, depth, tables)
    if rnd.random() < 0.6:
        return f"(SELECT {rnd.choice(['MAX', 'MIN', 'SUM', 'COUNT'])}({rnd.choice(inner)}{rnd.choice(['', ' + ' + rnd.choice(cols)])}) {f})" if rnd.random() < 0.9 else f"(SELECT COUNT(*) {f})"
    return f"(SELECT {num(inner + cols, 1)} {f} ORDER BY i{depth}.a LIMIT 1)"


def per_row():
    """A SELECT with subqueries that are run for each row."""
    k = rnd.randrange(4)
    if k == 3:
        cols, src = ["x.a", "x.b", "y.d"], f"t x {rnd.choice(['JOIN', 'LEFT JOIN', 'RIGHT JOIN', 'FULL JOIN'])} u y ON y.a = x.b"
    else:
        n = rnd.choice("tuv")
        cols, src = [f"x.{c}" for c in COLS[n] if c != "c"], f"{n} x"
    no = rnd.choice(["", "NOT "])
    test = f"{no}EXISTS (SELECT * {linked(cols, 1)[0]})" if rnd.random() < 0.5 else f"{one_linked(cols, 1)} {rnd.choice(['=', '<', '>='])} {num(cols, 1)}"
    also = f"{cond(cols, [], 1)} {rnd.choice(['AND', 'AND', 'OR'])} " if rnd.random() < 0.6 else ""
    if k == 0:
        return f"SELECT COUNT(*), SUM({one_linked(cols, 1)}) FROM {src} WHERE {also}{test}", True
    w = f" WHERE {also}{test}" if rnd.random() < 0.7 else ""
    return f"SELECT {cols[0]}, {one_linked(cols, 1)} FROM {src}{w} ORDER BY 1, 2", True


def mean(e):
    """SQLite's average is a float; for it `run` writes the quotient, which is rounded toward zero in both."""
    return f"AVG({rnd.choice(['', 'DISTINCT '])}⟦{e}⟧)"


def many(depth, text=False):
    if not text and rnd.random() < 0.15:
        return f"({union(False, True)})"
    f, ints, texts = source(depth)
    while text and not texts:
        f, ints, texts = source(depth)
    e = "c" if text else num(ints, 1)
    d = rnd.choice(["", "", "DISTINCT "])
    return f"(SELECT {d}{e} {f}{rnd.choice(['', '' if d else ' ORDER BY a LIMIT 3'])})"


def num(cols, depth=2):
    if depth > 1 and rnd.random() < 0.06:
        return one_value(depth - 1)
    k = rnd.randrange(8 if depth else 3)
    if k == 0:
        return str(rnd.randrange(-3, 7))
    if k == 1 or k == 2:
        return rnd.choice(cols)
    if k == 3:
        return "(" + num(cols, depth - 1) + ")"
    if k == 4:
        return "- " + num(cols, depth - 1)
    if k == 5:
        return few(cols, depth)
    return f"({num(cols, depth - 1)} {rnd.choice(['+', '-', '*'])} {num(cols, depth - 1)})"


def few(cols, depth):
    a, b, c = (num(cols, depth - 1) for _ in range(3))
    return rnd.choice([
        f"ABS({a})", f"COALESCE({a}, {b})", f"COALESCE({a}, {b}, {c})", f"LENGTH('{text()}')",
        f"LENGTH({word([], cols)})", f"NULLIF({a}, {b})", f"CAST(CAST({a} AS TEXT) AS INTEGER)", f"CAST({a} AS INTEGER)",
        f"CASE WHEN {a} < {b} THEN {c} END", f"CASE WHEN {a} IS NULL THEN {b} WHEN {b} > 1 THEN {c} ELSE {a} END",
        f"CASE {rnd.choice(cols)} WHEN 1 THEN {a} WHEN {b} THEN {c} ELSE 7 END",
    ])


def word(texts, cols, depth=2):
    """A text. Not all of SUBSTR: a place before the first counts from the end in SQLite, and a CAST of a text that is no number is 0 there."""
    if depth == 0 or rnd.random() < 0.3:
        return rnd.choice(texts) if texts and rnd.random() < 0.7 else rnd.choice(["'" + text() + "'", "' " + text() + "  '", "NULL"])
    a, b, c = (word(texts, cols, depth - 1) for _ in range(3))
    n = rnd.choice(["0", "1", "2", "1 + 1", "3"])
    return rnd.choice([
        f"({a} || {b})", f"({a} || {b} || {c})", f"SUBSTR({a}, {n})", f"SUBSTR({a}, {n}, {rnd.randrange(4)})", f"SUBSTR({a}, {n}, LENGTH({b}))",
        f"REPLACE({a}, {b}, COALESCE({c}, 'b'))", f"REPLACE({a}, '{rnd.choice('abB')}', {c})", f"TRIM({a})", f"LTRIM({a})", f"RTRIM({a})", f"UPPER({a})",
        f"NULLIF({a}, {b})", f"COALESCE({a}, {b})", f"CAST({rnd.choice(cols) if cols else 12} AS TEXT)",
    ])


def operand(cols):
    """Of IN and BETWEEN: it cannot be a `CASE e WHEN` (`sem::repeats`)."""
    while True:
        e = num(cols, 1)
        if "CASE" not in e:
            return e


def pattern():
    return "".join(rnd.choice(["%", "_", "a", "b", "B", "\u00e9"]) for _ in range(rnd.randrange(4)))


def choices(cols):
    """What `ways.rs` makes several paths of: equalities joined by OR, lists of values, and what else narrows a scan."""
    def one():
        c, d = rnd.choice(cols), rnd.choice(cols)
        return rnd.choice([
            f"{c} = {value()}", f"{c} = {value()}", f"{value()} = {c}", f"{c} = {d}", f"{c} IS NULL", f"{c} > {value()}",
            f"{c} IN ({', '.join(value() for _ in range(rnd.randrange(1, 5)))})", f"{c} IN {many(0)}",
            f"{c} IN (SELECT a FROM t WHERE 1 = 0)", f"({c} = {value()} AND {d} = {value()})",
        ])
    also = rnd.choice(["", "", f" AND {rnd.choice(cols)} {rnd.choice(['=', '<', '>='])} {value()}"])
    return f"({' OR '.join(one() for _ in range(rnd.randrange(1, 4)))}){also}"


def cond(cols, texts, depth=3):
    if depth == 3 and rnd.random() < 0.2:
        return choices(cols)
    if depth > 0 and rnd.random() < 0.12:
        no = rnd.choice(["", "NOT "])
        if rnd.random() < 0.3:
            return f"{no}EXISTS (SELECT {rnd.choice(['*', '1', 'a'])} {source(depth - 1)[0]})"
        if texts and rnd.random() < 0.4:
            return f"{rnd.choice(texts)} {no}IN {many(depth - 1, True)}"
        return f"{operand(cols)} {no}IN {many(depth - 1)}"
    k = rnd.randrange(9 if depth else 4)
    if k == 8:
        no = rnd.choice(["", "NOT "])
        if texts and rnd.random() < 0.5:
            t = rnd.choice(texts)
            return f"{rnd.choice([t, f'LOWER({t})', f'UPPER({t})', word(texts, cols)])} {no}LIKE '{pattern()}'"
        if rnd.random() < 0.3:
            return f"{word(texts, cols)} {rnd.choice(['=', '<>', '<', '>='])} {word(texts, cols)}"
        if rnd.random() < 0.5:
            return f"{operand(cols)} {no}BETWEEN {num(cols, 1)} AND {num(cols, 1)}"
        return f"{operand(cols)} {no}IN ({', '.join(rnd.choice([value(), num(cols, 1)]) for _ in range(rnd.randrange(1, 4)))})"
    if k < 3:
        return f"{num(cols, 1)} {rnd.choice(['=', '<>', '!=', '<', '<=', '>', '>='])} {num(cols, 1)}"
    if k == 3:
        if texts and rnd.random() < 0.6:
            return f"{rnd.choice(texts)} {rnd.choice(['=', '<', '>='])} '{text()}'"
        return f"{num(cols, 1)} IS {rnd.choice(['', 'NOT '])}NULL"
    if k == 4:
        return f"NOT ({cond(cols, texts, depth - 1)})"
    if k == 5:
        return f"({cond(cols, texts, depth - 1)})"
    return f"{cond(cols, texts, depth - 1)} {rnd.choice(['AND', 'AND', 'OR'])} {cond(cols, texts, depth - 1)}"


def where(cols, texts):
    return f" WHERE {cond(cols, texts)}" if rnd.random() < 0.8 else ""


def value():
    return rnd.choice(["NULL"] + [str(i) for i in range(-2, 7)])


def union(texts=True, few=False):
    """SELECTs joined by UNION and UNION ALL, of an INT and perhaps a TEXT column."""
    parts = []
    for _ in range(2 if few else rnd.randrange(2, 5)):
        f, ints, txt = source(1)
        k = rnd.randrange(6)
        c = [rnd.choice(["c", "c", f"'{text()}'"]) if txt else rnd.choice(["NULL", f"'{text()}'"])] if texts else []
        if k == 0:
            e, f = ["COUNT(*)"] + [f"MAX({x})" for x in c], f
        elif k == 1:
            e, f = ["NULL"] + c, f
        elif k == 2:
            e, f = [num(["1", "2"], 1)] + ([f"'{text()}'"] if texts else []), ""
        else:
            e = [num(ints, 1)] + c
        parts.append("SELECT " + rnd.choice(["", "", "", "DISTINCT "]) + ", ".join(e) + (" " + f if f else ""))
    return parts[0] + "".join(rnd.choice([" UNION ", " UNION ", " UNION ALL "]) + p for p in parts[1:])


def select():
    if rnd.random() < 0.12:
        return per_row()
    if rnd.random() < 0.12:
        two = rnd.random() < 0.7
        u = union(two)
        if rnd.random() < 0.3:
            return u, False
        d = [i + rnd.choice(["", " ASC", " DESC"]) for i in (["1", "2"] if two else ["1"])]
        u += " ORDER BY " + ", ".join(rnd.sample(d, len(d)))
        return u + (f" LIMIT {rnd.randrange(6)}" + rnd.choice(["", f" OFFSET {rnd.randrange(4)}"]) if rnd.random() < 0.5 else ""), True
    k = rnd.randrange(8)
    lim = f" LIMIT {rnd.randrange(5)}" + (f" OFFSET {rnd.randrange(4)}" if rnd.random() < 0.5 else "")
    if k == 0:  # ordered by the whole key, so that the order is fixed
        d = rnd.choice(["", " ASC", " DESC"])
        return f"SELECT *, 1 FROM t{where(['a', 'b'], ['c'])} ORDER BY b{d}, a{d}{lim}".replace("*, 1", "*"), True
    if k == 1:
        c = ["x.a", "b", "y.a", "d"]
        w = where(c, ["c"])
        return f"SELECT x.a, b, y.a AS k, d, {num(c)} FROM t x JOIN u AS y ON {cond(c, ['c'], 1)}{w}", False
    if k == 2:
        c = ["t.a", "b", "u.a", "d"]
        return f"SELECT COUNT(*), COUNT(b), COUNT(DISTINCT d), SUM({rnd.choice(['', 'DISTINCT '])}{num(c, 1)}), MIN(c), MAX(d), {mean(num(c, 1))} FROM t, u{where(c, ['c'])}", True
    if k == 3:
        h = f" HAVING {rnd.choice(['COUNT(*) > 1', 'SUM(a) < 5', 'COUNT(DISTINCT c) > 1', 'SUM(DISTINCT a - b) > 0', mean('a') + ' > 1', 'MIN(a) >= 0', 'b IS NOT NULL'])}" if rnd.random() < 0.6 else ""
        return f"SELECT b, COUNT(*) AS n, SUM(a + 1), COUNT(DISTINCT c), {mean('a + 1')} FROM t{where(['a', 'b'], ['c'])} GROUP BY b{h} ORDER BY n DESC, b{lim}", True
    if k > 5:
        c = ["x.a", "x.b", "y.a", "d"]
        on = rnd.choice(["y.a = x.b", "y.a = x.a", cond(c, ["x.c"], 1)])
        kind = rnd.choice(["LEFT", "LEFT OUTER", "RIGHT", "RIGHT OUTER", "FULL", "FULL OUTER"])
        w = where(c + ["y.a", "d"], ["c"])
        if k == 6:
            return f"SELECT x.a, b, c, y.a, d FROM t x {kind} JOIN u y ON {on}{w}", False
        d = c + ["z.a", "z.b"]
        j = rnd.choice(["JOIN", "INNER JOIN", kind + " JOIN", "LEFT JOIN", "RIGHT JOIN", "FULL JOIN"])
        if rnd.random() < 0.3:
            return f"SELECT x.a, COUNT(y.a), COUNT(*), SUM(d) FROM t x {kind} JOIN u y ON {on}{w} GROUP BY x.a ORDER BY x.a{lim}", True
        return f"SELECT x.a, y.a, d, z.a FROM t x {kind} JOIN u y ON {on} {j} t z ON {rnd.choice(['z.a = d', 'z.b = y.a', cond(d, ['x.c', 'z.c'], 1)])}{where(d, ['x.c'])}", False
    if k == 5:
        if rnd.random() < 0.6:
            es = rnd.choice([["b", "c"], ["b"], ["c", "b"], ["a % 3", "c"]])
            keys = ", ".join(e + rnd.choice(["", " DESC"]) for e in rnd.sample(es, len(es)))
            return f"SELECT DISTINCT {', '.join(es)} FROM t{where(['a', 'b'], ['c'])} ORDER BY {keys}{lim}", True
        if rnd.random() < 0.5:
            return f"SELECT DISTINCT COUNT(*), MAX(c) FROM t{where(['a', 'b'], ['c'])} GROUP BY b", False
        return f"SELECT * FROM v{where(['a', 'd'], ['c'])} ORDER BY a", True
    if rnd.random() < 0.5:
        return several()
    c = ["p.a", "q.a", "p.b", "q.b"]
    return f"SELECT p.a, q.a, q.c FROM t p, t q WHERE p.a = q.b AND {cond(c, ['p.c', 'q.c'], 2)}", False


def several():
    """Three or four tables, joined by columns of any two of them, so that another order than the one written is often the better."""
    ts = [(rnd.choice("tuv"), n) for n in "wxyz"[:rnd.randrange(3, 5)]]
    ints = {n: [f"{n}.{c}" for c in COLS[t] if c != "c"] for t, n in ts}
    names = [n for _, n in ts]
    on = [f"{n}.a = {rnd.choice(ints[rnd.choice([m for m in names if m != n])])}" for n in names if rnd.random() < 0.8]
    on += [f"{rnd.choice(ints[n])} {rnd.choice(['=', '=', 'IN', '<'])} {rnd.randrange(5)}".replace("IN ", "IN (2, 3, ") + "" for n in names if rnd.random() < 0.4]
    on = [e + ")" if "IN (" in e else e for e in on]
    if rnd.random() < 0.3:
        on.append(cond([c for n in names for c in ints[n]], [], 1))
    rnd.shuffle(on)
    w = f" WHERE {' AND '.join(on)}" if on else ""
    f = f"FROM {', '.join(f'{t} {n}' for t, n in ts)}{w}"
    if len(on) < 3 or rnd.random() < 0.3:
        return f"SELECT COUNT(*), MIN(w.a), SUM(x.a), MAX(y.a) {f}", True
    keys = ", ".join(f"{n}.a" for n in names)
    if rnd.random() < 0.3:
        return f"SELECT w.a, COUNT(*), SUM(x.a) {f} GROUP BY w.a ORDER BY w.a", True
    return f"SELECT {keys}, x.a + y.a {f}" + (f" ORDER BY {keys}" if rnd.random() < 0.5 else ""), False


def index():
    t = rnd.choice("tuv")
    n = f"{t}{rnd.randrange(3)}"  # SQLite's index names are global, ours the table's own
    if rnd.random() < 0.4:
        return f"DROP INDEX {rnd.choice(['', 'IF EXISTS '])}{n} ON {t}"
    if rnd.random() < 0.05:
        return rnd.choice([f"CREATE TABLE IF NOT EXISTS {t} (b INT PRIMARY KEY)", "DROP TABLE IF EXISTS absent"])
    cols = rnd.sample(COLS[t], rnd.randrange(1, len(COLS[t]) + 1))
    return f"CREATE {rnd.choice(['', '', 'UNIQUE '])}INDEX {rnd.choice(['', 'IF NOT EXISTS '])}{n} ON {t} ({', '.join(cols)})"


def small(cols):
    """What is stored does not grow from statement to statement: past 64 bits SQLite goes on with floats, and we do not."""
    e = num(cols, 1)
    return e if rnd.random() < 0.5 and "*" not in e and "+" not in e and "-" not in e else f"({e}) % 9973"


def upsert():
    t = rnd.choice("ttuv")
    n = [c for c in COLS[t] if c != "c"]
    k = rnd.randrange(3)
    if k == 0:
        s = rnd.choice("tuv")
        m = [c for c in COLS[s] if c != "c"]
        src = f"({', '.join(n)}) SELECT {small(m)}, {small(m)} FROM {s} WHERE {cond(m, [], 1)} ORDER BY a"
    else:
        src = "VALUES " + ", ".join(f"({value()}, {value()}{'' if t == 'u' else ', ' + repr(text())})" for _ in range(rnd.randrange(1, 5)))
    at = "(d, c)" if t == "v" and rnd.random() < 0.4 else "(c, d)" if t == "v" and rnd.random() < 0.2 else "(a)"
    if rnd.random() < 0.3:
        return f"INSERT INTO {t} {src} ON CONFLICT {rnd.choice(['', at])} DO NOTHING"
    e = n + [f"{t}.{n[0]}", f"excluded.{n[0]}", f"excluded.{n[1]}"]
    sets = [f"{n[1]} = {small(e)}"] + ([f"a = {rnd.choice(e)}"] if rnd.random() < 0.15 else []) + (["c = excluded.c"] if t != "u" and rnd.random() < 0.5 else [])
    w = f" WHERE {cond(e, [], 1)}" if rnd.random() < 0.4 else ""
    return f"INSERT INTO {t} {src} ON CONFLICT {at} DO UPDATE SET {', '.join(sets)}{w}"


def back(sql):
    """RETURNING, now and then. SQLite says nothing of the order of the rows, nor of what a subquery there sees of the table."""
    m = re.match("(?:INSERT INTO|UPDATE|DELETE FROM) (\\w+)", sql)
    if not m or rnd.random() < 0.6:
        return sql, True
    t = m[1]
    cols = {**COLS, "w": ["a"], "x": ["a"], "par": ["a", "b"], "two": ["a", "b"], "kid": ["a", "p", "k"], "low": ["a", "p", "k"], "far": ["a", "x"]}[t]
    n = [c for c in cols if c != "c"]
    e = lambda: rnd.choice([rnd.choice(cols), f"{t}.a", num(n, 1) + " AS k"])
    if t in "tuv" and rnd.random() < 0.1:
        return f"{sql} RETURNING a, (SELECT COUNT(*) FROM par)", False
    return f"{sql} RETURNING " + ("*" if rnd.random() < 0.3 else ", ".join(e() for _ in range(rnd.randrange(1, 4)))), False


def change_per_row():
    """UPDATE or DELETE with subqueries that are run for each row. SQLite runs those of SET between its writes, so there they read other tables."""
    t = rnd.choice("tuv")
    cols = [f"{t}.{c}" for c in COLS[t] if c != "c"]
    test = f"{rnd.choice(['', 'NOT '])}EXISTS (SELECT * {linked(cols, 1)[0]})" if rnd.random() < 0.5 else f"{one_linked(cols, 1)} {rnd.choice(['=', '<', '>='])} {num(cols, 1)}"
    also = f"{cond(cols, [], 1)} {rnd.choice(['AND', 'AND', 'AND', 'OR'])} " if rnd.random() < 0.6 else ""
    if rnd.random() < 0.35:
        return f"DELETE FROM {t} WHERE {also}{test}"
    c = [c for c in COLS[t] if c not in "ac"]
    sets = f"{rnd.choice(c)} = {one_linked(cols, 1, 'tuv'.replace(t, ''))}"
    w = rnd.choice(["", f" WHERE {also}{test}", f" WHERE {cond(cols, [], 1)}"])
    return f"UPDATE {t} SET {sets}{w}"


def change():
    if rnd.random() < 0.15:
        return change_per_row()
    if rnd.random() < 0.1:
        return index()
    if rnd.random() < 0.2:
        return upsert()
    k = rnd.randrange(8)
    if k == 6:
        rows = ", ".join(f"({value()}, {value()}, '{text()}')" for _ in range(rnd.randrange(1, 3)))
        return f"INSERT INTO v VALUES {rows}"
    if k == 7:
        return f"UPDATE v SET d = {small(['a', 'd'])}, c = '{text()}'{where(['a', 'd'], ['c'])}"
    if k < 3 and rnd.random() < 0.3:
        s = rnd.choice(["t", "t", "u", "v"])
        n = [c for c in COLS[s] if c != "c"]
        e = [small(n), small(n), word([] if s == "u" else ["c"], n, 1) if rnd.random() < 0.4 else "'" + text() + "'" if s == "u" else "c"]
        w = where(n, [] if s == "u" else ["c"])
        if rnd.random() < 0.2:
            return f"INSERT INTO t (a, c) {union(True, True)} ORDER BY 1, 2 LIMIT {rnd.randrange(1, 4)}"
        if rnd.random() < 0.5:
            return f"INSERT INTO t (c, a, b) SELECT {e[2]}, {e[0]}, {e[1]} FROM {s}{w}"
        g = rnd.random() < 0.3
        return f"INSERT INTO {rnd.choice('tv')} SELECT " + (f"{n[1]}, COUNT(*), 'g' FROM {s}{w} GROUP BY {n[1]}" if g else f"{', '.join(e)} FROM {s}{w} ORDER BY a LIMIT {rnd.randrange(1, 4)}")
    if k < 3:
        rows = ", ".join(f"({value()}, {value()}, '{text()}')" for _ in range(rnd.randrange(1, 4)))
        return f"INSERT INTO t VALUES {rows}"
    if k == 3:
        if rnd.random() < 0.4:
            return f"INSERT INTO u (a) VALUES ({value()})"
        return f"INSERT INTO u (d, a) VALUES ({value()}, {value()})"
    if k == 4:
        return f"DELETE FROM {rnd.choice('tuv')} WHERE a = {rnd.randrange(-2, 7)} OR a > {rnd.randrange(3, 9)}"
    return f"UPDATE t SET b = {small(['a', 'b'])}{where(['a', 'b'], ['c'])}"


setup = [
    "CREATE TABLE t (a INT NOT NULL, b INT CHECK (b % 7 <> 3 OR c > 'b'), c TEXT, PRIMARY KEY (a))",
    "CREATE TABLE u (a INT NOT NULL PRIMARY KEY CHECK (a <> 6), d INT CHECK (d <> 4) DEFAULT -2 CHECK (NOT d = a + 3))",
    "CREATE TABLE v (a INT NOT NULL PRIMARY KEY, d INT, c TEXT, CHECK (a <> COALESCE(d, 1) + 1), UNIQUE (d, c), CHECK (a < 9000 AND LENGTH(c) < 50))",
    "CREATE TABLE w (a INT NOT NULL PRIMARY KEY, c TEXT CHECK (c <> 'x' OR a % 3 > 0))",
    "CREATE INDEX w_c ON w (c)",
    "CREATE TABLE par (a INT NOT NULL PRIMARY KEY, b INT)",
    "CREATE TABLE two (a INT NOT NULL, c TEXT NOT NULL, b INT, PRIMARY KEY (c, a))",
    "CREATE TABLE kid (a INT NOT NULL PRIMARY KEY, p INT REFERENCES par, k INT REFERENCES kid (a) ON DELETE CASCADE)",
    "CREATE TABLE far (a INT NOT NULL PRIMARY KEY REFERENCES par (a), x INT, y TEXT, FOREIGN KEY (x, y) REFERENCES two (a, c))",
    "CREATE INDEX kid_p ON kid (p)",
    "CREATE TABLE low (a INT NOT NULL PRIMARY KEY, p INT REFERENCES par ON DELETE CASCADE, k INT REFERENCES kid ON DELETE CASCADE)",
]


def grow():
    """The table w gets columns, loses them, and is called x at times."""
    r = rnd.random()
    w = "x" if rnd.random() < 0.2 else "w"
    e = f"e{rnd.randrange(12)}"
    word = rnd.choice(["", "COLUMN "])
    if r < 0.2:
        d = rnd.choice(["", " DEFAULT NULL", " DEFAULT 'z'", " DEFAULT 'z' NOT NULL", " NOT NULL"])
        return f"ALTER TABLE {w} ADD {word}{e} TEXT{d}", True
    if r < 0.3:
        to = rnd.choice([f"e{i}" for i in range(12) if f"e{i}" != e])  # its own name is no error in SQLite
        return f"ALTER TABLE {w} RENAME {word}{e} TO {to}", True
    if r < 0.4:
        return f"ALTER TABLE {w} DROP {word}{rnd.choice([e, e, e, 'a'])}", True
    if r < 0.45:
        return f"ALTER TABLE {rnd.choice('wx')} RENAME TO {rnd.choice('wwx')}", True
    if r < 0.7:
        return f"INSERT INTO {w} (a, c) VALUES ({rnd.randrange(99)}, '{rnd.choice('xyz')}')", True
    if r < 0.75:
        return f"DELETE FROM {w} WHERE a < {rnd.randrange(20)}", True
    return f"SELECT * FROM {w} WHERE c {rnd.choice('=<>')} 'y' ORDER BY a", True


def family():
    """Tables with foreign keys. An UPDATE of a primary key is of one row, since SQLite checks it row by row."""
    n = lambda: str(rnd.randrange(8))
    z = lambda: rnd.choice(["NULL", n(), n(), n()])
    c = lambda: rnd.choice(["'a'", "'b'"])
    t = rnd.choice(["par", "two", "kid", "kid", "low", "far"])
    row = {"par": lambda: f"({n()}, {z()})", "two": lambda: f"({n()}, {c()}, {z()})", "kid": lambda: f"({n()}, {z()}, {z()})", "low": lambda: f"({n()}, {z()}, {z()})",
           "far": lambda: f"({n()}, {z()}, {rnd.choice([c(), c(), 'NULL'])})"}[t]
    r = rnd.random()
    if r < 0.3:
        return f"INSERT INTO {t} VALUES {', '.join(row() for _ in range(rnd.randrange(1, 4)))}", True
    if r < 0.35:
        return f"INSERT INTO kid (a, p, k) SELECT a + {n()}, {rnd.choice(['a', 'b'])}, {rnd.choice(['NULL', 'b', 'a'])} FROM par WHERE a > {n()}", True
    if r < 0.5:
        at = "(a, c)" if t == "two" else "(a)"
        own = {"par": "b", "two": "b", "kid": "p", "low": "p", "far": "x"}[t]
        sets = rnd.choice([f"{own} = excluded.{own}", f"{own} = {z()}", f"a = {n()}", f"a = excluded.a + 1, {own} = {z()}"])
        return f"INSERT INTO {t} VALUES {', '.join(row() for _ in range(rnd.randrange(1, 5)))} ON CONFLICT {at} DO {rnd.choice(['NOTHING', 'UPDATE SET ' + sets, 'UPDATE SET ' + sets])}", True
    if r < 0.65:
        at = f" AND c = {c()}" if t == "two" else ""
        return f"UPDATE {t} SET a = {n()} WHERE a = {n()}{at}", True
    if r < 0.8:
        s = {"par": f"b = {z()}", "two": f"b = a", "kid": rnd.choice([f"p = {z()}", f"k = {z()}", "k = a", "p = k", "k = NULL"]), "low": rnd.choice([f"p = {z()}", f"k = {z()}", "k = p"]), "far": rnd.choice([f"x = {z()}", f"y = {c()}", "x = a"])}[t]
        return f"UPDATE {t} SET {s} WHERE a {rnd.choice(['=', '<', '>'])} {n()}", True
    if r < 0.93:
        return f"DELETE FROM {t} WHERE a {rnd.choice(['=', '=', '<', '>', '<>'])} {n()}", True
    return f"SELECT * FROM {t} ORDER BY {'c, a' if t == 'two' else 'a'}", True


stmts = [(s, True) for s in setup] + [
    family() if rnd.random() < 0.2 else grow() if rnd.random() < 0.08 else select() if rnd.random() < 0.6 else (change(), True) for _ in range(count)
]
stmts = [back(s) if s.startswith(("INSERT", "UPDATE", "DELETE")) else (s, o) for s, o in stmts]
ours = subprocess.run([shell], input="\n".join(re.sub("[⟦⟧]", "", s) for s, _ in stmts) + "\n", capture_output=True, text=True, check=True)
ours = ours.stdout.splitlines()
assert len(ours) == len(stmts), (len(ours), len(stmts))
db = sqlite3.connect(":memory:", isolation_level=None)
db.execute("PRAGMA case_sensitive_like = ON")
db.execute("PRAGMA foreign_keys = ON")
SAME = {setup[2]: "CREATE TABLE v (a INT NOT NULL PRIMARY KEY, d INT, c TEXT, CHECK (a <> COALESCE(d, 1) + 1), CHECK (a < 9000 AND LENGTH(c) < 50)); CREATE UNIQUE INDEX unique_1 ON v (d, c)"}


def show(v):
    return "null" if v is None else f"'{v}'" if isinstance(v, str) else str(v)


class Answer:
    """All of it at once: a RETURNING that is not read to its end is still open."""

    def __init__(self, cur):
        self.description, self.rows, self.rowcount = cur.description, cur.fetchall(), cur.rowcount

    def fetchall(self):
        return self.rows


def own_rows(sql):
    """SQLite deletes row by row, and does not count one that an earlier one took with it by CASCADE. We, as PostgreSQL, count all that the
    condition names: so they are read first."""
    where, _, items = sql.removeprefix("DELETE FROM kid").partition(" RETURNING ")
    named = Answer(db.execute(f"SELECT {items or '*'} FROM kid{where}"))
    db.execute(sql).fetchall()
    if not items:
        named.description, named.rowcount = None, len(named.rows)
    return named


def run(sql):
    """SQLite checks UNIQUE row by row within an UPDATE, we at its end: so there the UNIQUE indexes are off during it."""
    sql = re.sub("AVG\\((.*?)⟦(.*?)⟧\\)", r"(SUM(\1\2) / COUNT(\1\2))", sql)
    if sql.startswith("DELETE FROM kid"):
        return own_rows(sql)
    uniq = db.execute("SELECT name, sql FROM sqlite_master WHERE sql LIKE 'CREATE UNIQUE%'").fetchall()
    if not sql.startswith("UPDATE") or not uniq:
        return Answer(db.execute(sql))
    db.execute("BEGIN")
    try:
        for n, _ in uniq:
            db.execute(f"DROP INDEX {n}")
        cur = Answer(db.execute(sql))
        for _, s in uniq:
            db.execute(s)
        db.execute("COMMIT")
        return cur
    except sqlite3.Error:
        db.execute("ROLLBACK")
        raise


kinds, bad = {}, 0
for (sql, ordered), got in zip(stmts, ours):
    try:
        if sql in SAME:
            db.executescript(SAME[sql])
            assert got == "done"
            continue
        cur = run(sql.split(" ON ")[0] if sql.startswith("DROP") else sql)
        if cur.description and not sql.startswith("ALTER"):
            rows = [",".join(map(show, r)) for r in cur.fetchall()]
            want = "rows " + ";".join(rows if ordered else sorted(rows))
            if not ordered and got.startswith("rows "):
                got = "rows " + ";".join(sorted(got[5:].split(";"))) if got[5:] else got
        else:
            want = "done" if sql.startswith(("CREATE", "DROP", "ALTER")) else f"count {cur.rowcount}"
    except sqlite3.IntegrityError as e:
        want = "error Unique" if "UNIQUE" in str(e) else "error ForeignKey" if "FOREIGN KEY" in str(e) else "error Check" if "CHECK" in str(e) else "error NotNull"
        if got in ("error Unique", "error NotNull", "error Check"):
            got = want  # which of a row's faults is named first differs
    except sqlite3.OperationalError as e:
        want = "error TableExists" if "already another table" in str(e) else "error NoSuchTable" if "no such table" in str(e) else "error NoSuchColumn" if "no such column" in str(e) else "error PrimaryKey" if "PRIMARY KEY" in str(e) else "error IndexExists" if "already exists" in str(e) else "error NoSuchIndex" if "no such index" in str(e) else "error DuplicateColumn" if "duplicate column" in str(e) else "error NotNull" if "NOT NULL" in str(e) else str(e)
    kinds[got.split()[0]] = kinds.get(got.split()[0], 0) + 1
    if got != want:
        bad += 1
        if bad <= 5:
            print(f"{sql}\n  ours:   {got}\n  sqlite: {want}")
print(f"seed {seed}: {len(stmts)} statements, {kinds}, {bad} differences")
sys.exit(bad > 0)
