import argparse

import numpy as np
from scipy import sparse
from scipy.linalg import eigvalsh

from sister_graphs import Graph


def energy(g):
    i = []
    j = []
    for a, b, u, v in g.S:
        i.extend([g.edge(a, u), g.edge(a, v)])
        j.extend([g.edge(b, v), g.edge(b, u)])
    n = len(g.E)
    h = sparse.csr_matrix((np.ones(len(i)), (i, j)), shape=(n, n))
    h = h+h.T
    t = np.array([[g.edge(a, b), g.edge(b, c), g.edge(c, a)] for a, b, c in g.tri])
    c = sparse.csr_matrix((np.ones(t.size), (np.repeat(np.arange(len(t)), 3), t.ravel())), shape=(len(t), n))
    assert np.all(h@np.ones(n) == g.d-2)
    assert np.all(c.T@np.ones(len(t)) == 1)
    return (g.d-2)*sparse.eye(n)-h, sparse.eye(n)-c.T@c/3


def compare(n):
    g = Graph(n)
    d, q = energy(g)
    a = (d-4*q).toarray()
    b = eigvalsh(a, check_finite=False, overwrite_a=True)
    t = np.count_nonzero(b < -1e-8)
    z = np.count_nonzero(abs(b) < 1e-8)
    print(f'G{n}', len(g.E), f'negative={t}', f'zero={z}', f'least={b[0]:.7f}', f'first positive={b[t+z]:.7f}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    options = parser.parse_args()
    for graph in options.graphs:
        compare(graph)
