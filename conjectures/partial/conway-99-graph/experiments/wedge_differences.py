import argparse
from collections import Counter
from itertools import combinations

import numpy as np
from flint import nmod_mat
from scipy import sparse

from period_pencil import nullspace
from sister_graphs import Graph
from square_lifts import exponents, relations


def differences(g, sums=False):
    axes = [[] for _ in range(g.v)]
    for a, b, c in g.tri:
        axes[a].append((b, c))
        axes[b].append((c, a))
        axes[c].append((a, b))
    seen = set()
    reps = []
    cols, coeff, diag = [], [], []
    for x, pairs in enumerate(axes):
        keep = x not in seen
        if keep:
            seen.update(h[x] for h in g.H)
        for (a, u), (b, v) in combinations(pairs, 2):
            if keep:
                reps.append(len(cols)//4)
            for i, j, s in [(a, b, 1), (a, v, -1), (u, b, -1), (u, v, 1)]:
                q, t = g.value(i, j)
                cols.append(q)
                coeff.append(1 if sums else s)
                diag.append(t)
    N = len(g.S)
    assert len(cols) == 4*N and len(reps) == len(g.reps)
    rows = np.repeat(np.arange(N), 4)
    plus = sparse.csr_matrix((coeff, (rows, cols)), shape=(N, N))
    minus = sparse.csr_matrix((np.multiply(coeff, diag), (rows, cols)), shape=(N, N))
    assert np.all(plus.getnnz(axis=0) == 4) and np.all(abs(plus).data == 1)
    return plus, minus, reps


def commutation(g):
    ri, col, val = [], [], []
    seen = set()
    pairs = []
    for i, j in g.E:
        if (i, j) not in seen:
            pairs.append((i, j))
            seen.update(g.move(h, (i, j)) for h in g.H)
    for k in g.reps:
        i, j, u, v = g.S[k]
        pairs.extend([(i, j), (u, v)])
    for r, (a, b) in enumerate(pairs):
        for x, y, w in [(i, b, 1) for i in g.nb[a]] + [(a, j, -1) for j in g.nb[b]]:
            z = g.value(x, y)
            if z:
                ri.append(r)
                col.append(z[0])
                val.append(w)
    return sparse.csr_matrix((val, (ri, col)), shape=(len(pairs), len(g.S)))


def rank(M, q):
    if not min(M.shape):
        return 0
    return nmod_mat((M % q).tolist(), q).rank()


def readings(g, W):
    row = abs(W).indices.reshape((-1, 4))
    a = np.repeat(row[:, 0], 3)
    b = row[:, 1:].reshape(-1)
    cols = np.stack([a, b], 1).reshape(-1)
    rows = np.repeat(np.arange(len(a)), 2)
    diff = sparse.csr_matrix((np.tile([1, -1], len(a)), (rows, cols)), shape=(len(a), len(g.S)))
    seen = set()
    edges = []
    for i, j, k in g.tri:
        if (i, j, k) not in seen:
            seen.update(tuple(sorted((int(h[i]), int(h[j]), int(h[k])))) for h in g.H)
            edges.extend([(i, j), (j, k), (k, i)])
    terms = [(r, g.value(z, y)[0]) for r, (x, y) in enumerate(edges) for z in g.nb[x] if g.value(z, y)]
    t, s = zip(*terms)
    loads = sparse.csr_matrix((np.ones(len(t), int), (t, s)), shape=(len(edges), len(g.S)))
    return diff, loads


def experiment(g, q, sums=False):
    plus, minus, reps = differences(g, sums)
    comp = sparse.csgraph.connected_components(abs(plus).T@abs(plus))[1]
    sizes = Counter(map(int, np.bincount(comp)))
    W, Z = plus[reps], minus[reps]
    M = relations(g)
    C = commutation(g)
    diff, loads = readings(g, W)
    n, N = len(g.reps), len(g.S)
    w = pow(2, (q-1)//3, q)
    assert w != 1 and (w*w+w+1) % q == 0
    roots = np.array([1, w, w*w % q], dtype=np.int64)
    totals = np.zeros(7, int)
    for c in exponents(g.H):
        scale = roots[c[g.h]]
        P = sparse.csr_matrix((scale, (np.arange(N), g.o)), shape=(N, n))
        R = sparse.csr_matrix((scale*g.s, (np.arange(N), g.o)), shape=(N, n))
        U = nullspace((W@P).toarray(), q)
        V = nullspace((Z@R).toarray(), q)
        comm = (C@P)@U
        a, b, shift, value = M
        neg = sparse.csr_matrix((roots[c[shift]]*value, (a, b)), shape=(2*n, n))@V
        H = U@nullspace(comm, q) % q
        f = ((loads@P)@H) % q
        grad = np.vstack([f[::3]-f[1::3], f[1::3]-f[2::3]])
        extra = (diff@P)@H
        totals += (2 if c.any() else 1)*np.array([U.shape[1], V.shape[1], H.shape[1],
                                                  V.shape[1]-rank(neg, q), rank(extra, q), rank(f, q), rank(grad, q)])
    return dict(sizes), dict(zip(['plus', 'minus', 'C', 'M', 'extra', 'edge', 'gradient'], map(int, totals)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--prime', type=int, default=1000003)
    parser.add_argument('--sums', action='store_true')
    options = parser.parse_args()
    for graph in options.graphs:
        print(f'G{graph}', options.prime, *experiment(Graph(graph), options.prime, options.sums), flush=True)
