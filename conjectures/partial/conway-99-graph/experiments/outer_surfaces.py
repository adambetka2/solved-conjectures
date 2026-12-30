import argparse

import numpy as np
from flint import nmod_mat

from scipy import sparse
from scipy.sparse.csgraph import connected_components

from period_pencil import Graph, PRIME, nullspace, period_blocks
from rational_surfaces import perimeter, triangle_maps


def region(g, triangle):
    outer = ~g.A[list(triangle)].any(axis=0)
    assert not np.any(outer[list(triangle)])
    rows = np.flatnonzero(outer)
    assert len(rows) == g.v-3*(g.d-1)
    assert np.all(g.A[np.ix_(rows, rows)].sum(axis=1) == g.d-6)
    return outer


def restrictions(g, outer):
    e = np.array(g.E)
    edges = np.flatnonzero(outer[e].all(axis=1))
    s = np.array(g.S)
    squares = np.flatnonzero(outer[s].all(axis=1))
    t = np.array(g.tri)
    triangles = np.flatnonzero(outer[t].all(axis=1))
    ix = {j: i for i, j in enumerate(edges)}
    c = np.zeros((len(squares)+len(triangles), len(edges)+1), dtype=np.int64)
    for r, k in enumerate(squares):
        i, j, u, v = g.S[k]
        c[r, -1] = 1
        for a in (i, j):
            for b in (u, v):
                c[r, ix[g.edge(a, b)]] = 1
    for r, k in enumerate(triangles, len(squares)):
        a, b, d = g.tri[k]
        for x, y in ((a, b), (a, d), (b, d)):
            c[r, ix[g.edge(x, y)]] = 1
    return c, squares, triangles


def measure(n, q, tip, unrestricted=False):
    g = Graph(n)
    t = g.tri[tip]
    c, squares, triangles = restrictions(g, region(g, t))
    if unrestricted:
        c = c[:, :-1]
    B = np.hstack([p[squares] for p in period_blocks(g, q)])
    P = np.vstack([B, np.zeros((len(triangles), B.shape[1]), dtype=np.int64)])
    r = nmod_mat(c.tolist(), q).rank()
    nr = nmod_mat(np.hstack([c, P]).tolist(), q).rank()
    p = P.shape[1]
    return t, len(squares), len(triangles), len(c)-r, p, nr-r, p+r-nr


def layer_measure(n, q, tip):
    g = Graph(n)
    t = g.tri[tip]
    outer = region(g, t)
    c, sq, tr = restrictions(g, outer)
    c = c[:, :-1]
    edges, squares, triangles = (np.array(s) for s in (g.E, g.S, g.tri))
    eo = np.flatnonzero(outer[edges].all(axis=1))
    col, _ = triangle_maps(g)
    tri_inc = sparse.csr_matrix((np.ones(col.size, dtype=np.int64),
                                (np.arange(len(triangles)).repeat(3), col.ravel())),
                               shape=(len(triangles), len(edges)))
    matrix = sparse.vstack([perimeter(g).T, tri_inc], format="csr")
    P = np.hstack([p[:len(squares)] for p in period_blocks(g, q)])
    readings = np.vstack([P[sq], np.zeros((len(tr), P.shape[1]), np.int64)])
    W = nullspace(np.hstack([c, readings]), q)
    assert nmod_mat(c.tolist(), q).rank() == len(eo)
    X = P@W[len(eo):] % q
    m = X.shape[1]
    if not m:
        return t, m
    B = np.zeros((len(edges), m), dtype=np.int64)
    B[eo] = W[:len(eo)]
    Y = (np.vstack([X, np.zeros((len(triangles), m), np.int64)]) + matrix@B) % q
    levels = np.r_[(~outer[squares]).sum(axis=1), (~outer[triangles]).sum(axis=1)]
    assert not np.any(Y[levels == 0])
    fringe = np.flatnonzero(np.asarray(g.A, dtype=int)[list(t)].sum(axis=0) == 1)
    count, labels = connected_components(sparse.csr_matrix(g.A[np.ix_(fringe, fringe)]))
    groups = []
    crossing = (~outer[edges]).sum(axis=1) == 1

    def rank(A):
        return nmod_mat((A % q).tolist(), q).rank() if A.size else 0

    for i in fringe:
        sel = (levels == 1) & np.r_[(squares == i).any(axis=1), (triangles == i).any(axis=1)]
        js = np.flatnonzero(crossing & (edges == i).any(axis=1))
        A = matrix[sel][:, js].toarray()
        N = nullspace(A.T, q)
        groups.append((N.T@Y[sel]) % q)
    blocks = [np.vstack([g for g, j in zip(groups, labels) if j == i]) for i in range(count)]
    partial = [rank(np.vstack(blocks[:i])) for i in range(1, count+1)]
    return t, m, sorted(set(map(rank, groups))), list(map(rank, blocks)), partial


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--prime", type=int, choices=(PRIME, 65539), default=PRIME)
    parser.add_argument("--triangle", type=int, default=0)
    parser.add_argument("--all-cycles", action="store_true")
    parser.add_argument("--layers", action="store_true")
    args = parser.parse_args()
    for n in args.graphs:
        if args.layers:
            data = layer_measure(n, args.prime, args.triangle)
        else:
            data = measure(n, args.prime, args.triangle, args.all_cycles)
        print(f"G{n}", args.prime, *data, flush=True)
