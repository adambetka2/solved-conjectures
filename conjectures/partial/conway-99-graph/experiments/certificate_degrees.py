import argparse
import itertools
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

import flint
import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import subgraph_counts as sc

PRIMES = (2147483647, 2147483629)
CACHE = {}


def edge(a, b):
    return (a, b) if a < b else (b, a)


def key(edges):
    edges = tuple(sorted(edges))
    hit = CACHE.get(edges)
    if hit is None:
        verts = sorted({v for e in edges for v in e})
        pos = {v: i for i, v in enumerate(verts)}
        hit = sc.canon(len(verts), [(pos[a], pos[b]) for a, b in edges]) if edges else (0, ())
        CACHE[edges] = hit
    return hit


def graphs(d, n):
    out = [[(0, ())]]
    seen = {(0, ())}
    for _ in range(d):
        nxt = []
        for v, es in out[-1]:
            have = set(es)
            new = [(a, b) for a in range(v) for b in range(a + 1, v) if (a, b) not in have]
            new += [(a, v) for a in range(v)] + [(v, v + 1)]
            for c in new:
                g = key(es + (c,))
                if g[0] <= n and g not in seen:
                    seen.add(g)
                    nxt.append(g)
        out.append(nxt)
    return out


def vertex_rows(g, n, k):
    v, es = g
    have = set(es)
    seen = set()
    for i in range(v + 1):
        size = v + (i == v)
        if size > n:
            continue
        mark = sc.canon(size, list(es), [int(x == i) for x in range(size)])
        if mark in seen:
            continue
        seen.add(mark)
        row = defaultdict(int)
        row[g] -= k
        for j in range(size):
            if j != i:
                e = edge(i, j)
                row[g if e in have else key(es + (e,))] += 1
        if n > size:
            row[key(es + ((i, size),))] += n - size
        yield row


def pair_rows(g, n, lam, mu):
    v, es = g
    have = set(es)
    seen = set()
    pairs = [(i, j) for i in range(v) for j in range(i + 1, v)]
    pairs += [(i, v) for i in range(v)] + [(v, v + 1)]
    for i, j in pairs:
        size = max(v, j + 1)
        if size > n:
            continue
        mark = sc.canon(size, list(es), [int(x in (i, j)) for x in range(size)])
        if mark in seen:
            continue
        seen.add(mark)
        row = defaultdict(int)
        row[g] -= mu
        e = edge(i, j)
        row[g if e in have else key(es + (e,))] += mu - lam
        for c in range(size):
            if c not in (i, j):
                add = tuple(x for x in (edge(i, c), edge(c, j)) if x not in have)
                row[key(es + add) if add else g] += 1
        if n > size:
            row[key(es + ((i, size), (j, size)))] += n - size
        yield row


def system(d, n, k, lam, mu):
    levels = graphs(d, n)
    cols = [g for lev in reversed(levels) for g in lev]
    index = {g: c for c, g in enumerate(cols)}
    rows = []
    for e, lev in enumerate(levels):
        for g in lev:
            if e + 1 <= d:
                rows += [(e + 1, r) for r in vertex_rows(g, n, k)]
            if e + 2 <= d:
                rows += [(e + 2, r) for r in pair_rows(g, n, lam, mu)]
    return levels, cols, index, rows


def matrix(rows, index, first):
    data, ri, ci = [], [], []
    for r, (_, row) in enumerate(rows):
        for g, c in row.items():
            if c:
                data.append(c)
                ri.append(r)
                ci.append(index[g] - first)
    return sp.csr_matrix((np.array(data, dtype=np.int64), (ri, ci)), shape=(len(rows), len(index)))


def reduced(a, p, rng, chunk=4096):
    r, c = a.shape
    if r <= c + 40:
        return np.asarray(a.todense()) % p
    s = c + 40
    out = np.zeros((s, c), dtype=np.int64)
    for start in range(0, r, chunk):
        block = a[start:start + chunk]
        mix = rng.integers(0, p, size=(s, block.shape[0]), dtype=np.int64)
        out = (out + np.asarray((block.T @ mix.T).T)) % p
    return out


def rank(m, p):
    return flint.nmod_mat(m.shape[0], m.shape[1], m.ravel().tolist(), p).rank() if m.size else 0


def rational(x, p):
    r0, r1, s0, s1 = p, x % p, 0, 1
    while r1 * r1 * 2 > p:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    if s1 == 0 or s1 * s1 * 2 > p:
        return None
    return Fraction(r1, s1) if s1 > 0 else Fraction(-r1, -s1)


def determined(m, p, cols, limit):
    b, rk = flint.nmod_mat(m.shape[0], m.shape[1], m.ravel().tolist(), p).rref()
    last = m.shape[1] - 1
    out = {}
    for r in range(rk):
        entries = [(c, int(b[r, c])) for c in range(m.shape[1]) if int(b[r, c])]
        if len(entries) <= 2 and entries[0][0] != last and all(c == last for c, _ in entries[1:]):
            g = cols[entries[0][0]]
            if len(g[1]) <= limit:
                t = entries[1][1] if len(entries) == 2 else 0
                out[g] = rational(-t % p, p)
    return out


def describe(g):
    return "%d:%s" % (g[0], "".join("%d%d" % e for e in g[1]))


def cmd_test(args):
    t0 = time.time()
    levels, cols, index, rows = system(args.degree, args.n, args.k, args.lam, args.mu)
    print("graphs per edge count", [len(lev) for lev in levels])
    print("rows", len(rows), "built in %.1fs" % (time.time() - t0))
    rng = np.random.default_rng(args.seed)
    total = len(cols)
    for d in range(1, args.degree + 1):
        width = sum(len(lev) for lev in levels[:d + 1])
        first = total - width
        sub = [x for x in rows if x[0] <= d]
        idx = {g: index[g] for g in cols[first:]}
        verdicts = []
        for p in args.primes:
            m = reduced(matrix(sub, idx, first), p, rng)
            full, short = rank(m, p), rank(m[:, :-1], p)
            verdicts.append((p, full, short))
        cert = {f > s for _, f, s in verdicts}
        line = "degree %d unknowns %d rows %d rank %s certificate %s" % (
            d, width, len(sub), "/".join(str(f) for _, f, _ in verdicts),
            "yes" if cert == {True} else "no" if cert == {False} else "primes disagree")
        if cert == {False}:
            line += " free %d" % (width - 1 - verdicts[0][1])
        print(line, "%.1fs" % (time.time() - t0), flush=True)
        if args.show and cert == {False} and d <= args.show_upto:
            m = reduced(matrix(sub, idx, first), args.primes[0], rng)
            vals = determined(m, args.primes[0], cols[first:], args.show)
            for g in sorted(vals, key=lambda g: (len(g[1]), g)):
                print("   fixed", describe(g), vals[g])


def injections(h, adj, nv):
    v, es = h
    nbr = [[] for _ in range(v)]
    for a, b in es:
        nbr[b].append(a) if a < b else nbr[a].append(b)
    count = 0
    image = [0] * v

    def go(x, used):
        nonlocal count
        if x == v:
            count += 1
            return
        for y in range(nv):
            if not used >> y & 1 and all(adj[image[w]][y] for w in nbr[x]):
                image[x] = y
                go(x + 1, used | 1 << y)

    go(0, 0)
    return count


def cmd_control(args):
    nv = 9
    adj = [[0] * nv for _ in range(nv)]
    for a, b in itertools.combinations(range(nv), 2):
        if (a // 3 == b // 3) != (a % 3 == b % 3):
            adj[a][b] = adj[b][a] = 1
    levels, cols, index, rows = system(args.degree, nv, 4, 1, 2)
    value = {}
    for g in cols:
        fall = 1
        for t in range(g[0]):
            fall *= nv - t
        value[g] = Fraction(injections(g, adj, nv), fall)
    bad = sum(1 for _, row in rows if sum(c * value[g] for g, c in row.items()) != 0)
    print("grid 3x3: unknowns", len(cols), "rows", len(rows), "rows violated by the true counts", bad)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("test")
    t.add_argument("--degree", type=int, default=6)
    t.add_argument("--n", type=int, default=99)
    t.add_argument("--k", type=int, default=14)
    t.add_argument("--lam", type=int, default=1)
    t.add_argument("--mu", type=int, default=2)
    t.add_argument("--primes", type=int, nargs="+", default=list(PRIMES))
    t.add_argument("--seed", type=int, default=1)
    t.add_argument("--show", type=int, default=0)
    t.add_argument("--show-upto", type=int, default=7)
    c = sub.add_parser("control")
    c.add_argument("--degree", type=int, default=6)
    args = ap.parse_args()
    {"test": cmd_test, "control": cmd_control}[args.cmd](args)


if __name__ == "__main__":
    main()
