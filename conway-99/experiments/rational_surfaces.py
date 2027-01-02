import argparse

import numpy as np
from flint import nmod_mat
from scipy import sparse

from period_pencil import Graph, PRIME, period_blocks, validate


def perimeter(g):
    edges = [g.edge(i, j) for x, y, u, v in g.S for i in [x, y] for j in [u, v]]
    values = np.ones(4*len(g.S), np.int64)
    return sparse.csr_matrix((values, (edges, np.arange(len(g.S)).repeat(4))),
                             shape=(len(g.E), len(g.S)))


def triangle_maps(g):
    rows = np.array(g.tri)
    cols = np.array([[g.edge(b, c), g.edge(a, c), g.edge(a, b)] for a, b, c in g.tri])
    val = np.ones(len(g.E), dtype=np.int64)
    loads = sparse.csr_matrix((val, (rows.ravel(), cols.ravel())), shape=(g.v, len(g.E)))
    return cols, loads


def measure(n, q):
    g = Graph(n)
    M = perimeter(g)
    tri, load = triangle_maps(g)
    total = np.zeros(7, dtype=int)

    def rank(X):
        return nmod_mat((X % q).tolist(), q).rank()

    for P in period_blocks(g, q):
        validate(g, P, q)
        B, alpha = P[:len(g.S)], P[len(g.S):]
        f = (M@B) % q
        a, b, c = f[tri.T]
        r = (2*(load@f)) % q
        assert np.array_equal(r, (g.A@alpha-g.d*alpha) % q)
        assert not np.any(r.sum(axis=0) % q)
        p = B.shape[1]
        l = rank(r)
        assert l == rank(alpha) == rank(np.vstack([b-a, c-a]))
        ee = rank(g.A@r+5*r)
        ff = rank(g.A@r-4*r)
        total += [p, l, p-l, p-rank(f), ee, ff, ee+ff-l]
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--prime", type=int, choices=(PRIME, 65539), default=PRIME)
    args = parser.parse_args()
    for n in args.graphs:
        print(f"G{n}", args.prime, *measure(n, args.prime), flush=True)
