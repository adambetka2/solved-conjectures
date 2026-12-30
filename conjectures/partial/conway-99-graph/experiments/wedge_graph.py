import argparse
from collections import Counter
from itertools import combinations

import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components

from period_pencil import period_blocks, nullspace
from rational_surfaces import perimeter, triangle_maps
from sister_graphs import Graph, PRIME
from square_lifts import exponents
from wedge_differences import rank


def angles(g):
    pairs = [[] for _ in range(g.v)]
    for x, y, z in g.tri:
        pairs[x].append((y, z))
        pairs[y].append((z, x))
        pairs[z].append((x, y))
    seen = set()
    for x, axes in enumerate(pairs):
        rep = x not in seen
        if rep:
            seen.update(t[x] for t in g.H)
        for a, b in combinations(axes, 2):
            yield rep, a, b


def incidence(g, mixed):
    rows, cols, signs, reps = [], [], [], []
    n = len(g.S)
    for r, (rep, a, b) in enumerate(angles(g)):
        if rep:
            reps.append(r)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                k, d = g.value(x, y)
                rows.append(r)
                cols.append(2*k+int(d < 0))
                signs.append([1 if mixed or x < y else -1, (-1)**i, (-1)**j])
    assert len(rows) == 4*n
    s, l, w = np.array(signs, np.int64).T
    D = [sparse.csr_matrix((s*t, (rows, cols)), shape=(n, 2*n)) for t in (l*w, np.ones_like(l), l, w)]
    G = abs(D[0])
    assert np.all(G.getnnz(axis=0) == 2) and np.all(G.getnnz(axis=1) == 4)
    B = G@G.T-sparse.eye(n, dtype=np.int64, format='csr')*4
    assert np.all(B.data == 1) and np.all(B.getnnz(axis=0) == 4)
    c, labels = connected_components(B)
    sizes = dict(Counter(map(int, np.bincount(labels))))
    assert c == sum(sizes.values())
    return D, reps, sizes


def equations(g, mixed):
    rows, cols, vals = [], [], []
    for k, (x, y, u, v) in enumerate(g.S):
        for j, (a, b) in enumerate(((x, y), (u, v))):
            terms = [(i, b, 1) for i in g.nb[a]] + [(a, i, 1 if mixed else -1) for i in g.nb[b]]
            if mixed:
                terms.append((a, b, 1))
            for s, t, z in terms:
                h = g.value(s, t)
                if h:
                    rows.append(2*k+j)
                    cols.append(h[0])
                    vals.append(z*(h[1] if mixed else 1))
    return sparse.csr_matrix((vals, (rows, cols)), shape=(2*len(g.S), len(g.S)))


def tracks(g):
    N = 2*len(g.S)
    step = [[] for _ in range(N)]
    for _, (a, u), (b, v) in angles(g):
        for i, j, k, l in [(a, b, u, v), (a, v, u, b)]:
            p, x = g.value(i, j)
            r, y = g.value(k, l)
            e = 2*p+int(x < 0)
            f = 2*r+int(y < 0)
            s = 1 if (i < j) == (k < l) else -1
            step[e].append((f, s))
            step[f].append((e, s))
    found = set()
    sizes = Counter()
    for x, adj in enumerate(step):
        if x in found:
            continue
        p = x
        y, sign = adj[0]
        size = 1
        found.add(x)
        while y != x:
            assert y not in found
            found.add(y)
            size += 1
            k, t = next(pair for pair in step[y] if pair[0] != p)
            p, y = y, k
            sign *= t
        sizes[size*sign] += 1
    assert len(found) == N
    return dict(sorted(sizes.items(), key=lambda p: abs(p[0])))


def ladders(g):
    tips = {(x, y): (z, t) for t, tri in enumerate(g.tri) for x in tri for y in tri if y != x for z in tri if z != x and z != y}
    seen = set()
    sizes = Counter()
    vectors = []
    order = []
    for x, y, u, v in g.S:
        for i, j, center in [(x, y, u), (u, v, x)]:
            if tuple(sorted((i, j))) in seen:
                continue
            a, b, t = i, j, center
            size = 0
            vec = np.zeros(len(g.tri), dtype=np.int64)
            while tuple(sorted((a, b))) not in seen:
                seen.add(tuple(sorted((a, b))))
                a, p = tips[t, a]
                b, r = tips[t, b]
                vec[p] += (-1)**size
                vec[r] -= (-1)**size
                size += 1
                s, sign = g.value(a, b)
                k, l = g.S[s][2:] if sign > 0 else g.S[s][:2]
                assert t in (k, l)
                t = k+l-t
            assert {a,b} == {i,j} and t == center and size >= 3
            signed = size if a == i else -size
            sizes[signed] += 1
            if (a == i) == (size % 2 == 0):
                vectors.append(vec)
                order.append(size)
    assert len(seen) == 2*len(g.S)
    M = np.array(vectors, np.int64).reshape(-1,len(g.tri))
    T = sparse.csr_matrix((np.ones(len(g.E), np.int64),
                           (np.array(g.tri).ravel(), np.repeat(np.arange(len(g.tri)), 3))),
                          shape=(g.v,len(g.tri)))
    assert not np.any(T@M.T)
    summary = dict(sorted(sizes.items(), key=lambda p: abs(p[0])))
    assert summary == tracks(g)
    return summary, np.array(order), M


def trades(g, q):
    sizes, order, M = ladders(g)
    r = [(int(k),rank(M[order <= k], q)) for k in sorted(set(order))]
    assert np.all(M.sum(axis=1) == 0)
    return sizes, r


def trade_loads(g, q):
    _, order, M = ladders(g)
    tri, load = triangle_maps(g)
    Z = perimeter(g)
    short = sparse.csr_matrix(M[order == 3])
    long = sparse.csr_matrix(M[order > 3])
    total = np.zeros(7, dtype=np.int64)
    for P in period_blocks(g, q):
        f = Z@P[:len(g.S)] % q
        a, b, c = f[tri.T]
        r = (load@f) % q
        j = nullspace(r, q)
        d = (a@j) % q
        assert np.array_equal(d, b@j % q) and np.array_equal(d, c@j % q)
        full = a+b+c
        r1 = rank(short@d, q)
        r2 = rank(long@d, q)
        r3 = rank(np.vstack([short@d, long@d]), q)
        total += [f.shape[1], j.shape[1], rank(d, q), r1, r2, r3, rank(np.vstack([short@full, long@full]), q)]
    return list(map(int,total))


def measurement(g, q, mixed):
    D, reps, sizes = incidence(g, mixed)
    n = len(g.S)
    L = equations(g, mixed)
    compress = [a[reps]@L for a in D]
    full = L[np.column_stack((2*np.array(g.reps), 2*np.array(g.reps)+1)).ravel()]
    total = np.zeros(5, np.int64)
    w = pow(2, (q-1)//3, q)
    assert w != 1 and (w*w+w+1) % q == 0
    roots = np.array([1, w, w*w % q], dtype=np.int64)
    for c in exponents(g.H):
        scale = roots[c[g.h]]
        P = sparse.csr_matrix((scale*g.s if mixed else scale, (np.arange(n), g.o)),
                              shape=(n, len(g.reps)))
        a, b, l, r = [(C@P).toarray() % q for C in compress]
        ready = [a, b, np.vstack((l, r)), np.vstack((a, b)), (full@P).toarray()]
        ranks = np.array([rank(M, q) for M in ready])
        assert np.all(ranks[:4] <= ranks[-1])
        total += (2 if c.any() else 1)*ranks
    return sizes, list(map(int, n-total))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+', choices=range(9))
    parser.add_argument('--prime', type=int, default=PRIME, choices=[PRIME, 65539])
    parser.add_argument('--mixed', action='store_true')
    parser.add_argument('--tracks', action='store_true')
    parser.add_argument('--loads', action='store_true')
    args = parser.parse_args()
    for n in args.graphs:
        g = Graph(n)
        if args.loads:
            print(f'G{n}', args.prime, trade_loads(g, args.prime), flush=True)
        elif args.tracks:
            print(f'G{n}', args.prime, *trades(g, args.prime), flush=True)
        else:
            print(f'G{n}', args.prime, *measurement(g, args.prime, args.mixed), flush=True)
