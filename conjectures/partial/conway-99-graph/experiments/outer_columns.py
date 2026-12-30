import argparse

import numpy as np
from scipy import sparse

from outer_surfaces import region
from period_pencil import nullspace
from sister_graphs import Graph
from square_lifts import exponents, relations


def mixed_blocks(g, q):
    n = len(g.reps)
    w = pow(2, (q-1)//3, q)
    assert w != 1 and (w*w+w+1) % q == 0
    roots = np.array([1, w, w*w % q], dtype=np.int64)
    r, col, shift, coeff = relations(g)
    for exponent in exponents(g.H):
        for c in ([exponent, (-exponent) % 3] if exponent.any() else [exponent]):
            A = sparse.csr_matrix((coeff*roots[c[shift]], (r, col)), shape=(2*n, n))
            U = nullspace(A.toarray(), q)
            if U.shape[1]:
                yield U[g.o]*(g.s*roots[c[g.h]])[:, None] % q


def lower_kernels(A, stages, q):
    dim = A.shape[1]
    result = []
    K = None
    for stage in stages:
        start = 0
        while dim and start < len(stage):
            stop = min(start+max(2*dim, 256), len(stage))
            part = A[stage[start:stop]]
            if sparse.issparse(part):
                part = part.toarray()
            B = part if K is None else part@K % q
            change = nullspace(B, q)
            dim = change.shape[1]
            if dim < B.shape[1]:
                K = change if K is None else K@change % q
            start = stop
        result.append(dim)
    return [A.shape[1], *result]


def readings(g, tip):
    T = g.tri[tip]
    exterior = region(g, T)
    B = ~exterior
    B[list(T)] = False
    s = np.array(g.S)
    v = B[s]
    inside = v.any(axis=1)
    both = v[:, :2].all(axis=1) | v[:, 2:].all(axis=1)
    polar = np.isin(s, T).any(axis=1)
    shell = np.flatnonzero(exterior)
    counts = np.bincount(s[~inside].ravel(), minlength=g.v)[shell]
    assert np.all(~inside == exterior[s].all(axis=1))
    steps = [polar, both & ~polar, inside & ~(both | polar)]
    stages = [np.flatnonzero(t) for t in steps]
    assert sum(map(len, stages)) == inside.sum()
    return T, len(shell), (int(counts.min()), int(counts.max())), stages


def edge_readings(g, tip):
    pair = g.E[tip]
    exterior = ~g.A[list(pair)].any(axis=0)
    s = np.array(g.S)
    v = ~exterior[s]
    inside = v.any(axis=1)
    both = v[:, :2].all(axis=1) | v[:, 2:].all(axis=1)
    polar = np.isin(s, pair).any(axis=1)
    assert np.all(~polar | both)
    stages = [np.flatnonzero(t) for t in (polar, both & ~polar, inside & ~both)]
    count = exterior[np.array(g.tri)].all(axis=1).sum()
    print('Outer triangles', int(count), 'inside', int(v.all(axis=1).sum()), flush=True)
    return pair, int(exterior.sum()), None, stages


def experiment(n, q, tip, full, edge=False):
    g = Graph(n)
    t, size, counts, stages = edge_readings(g, tip) if edge else readings(g, tip)
    full_turns = lower_kernels(g.rotations(), stages+[np.arange(len(g.S))], q)
    rotations = [x-full_turns[-1] for x in full_turns[:-1]]
    print(f'G{n}', t, size, counts, list(map(len, stages)), q, 'rotation', rotations, 'relations', full_turns[-1], flush=True)
    if full:
        M = np.hstack(list(mixed_blocks(g, q)))
        print(f'G{n}', t, q, 'mixed', lower_kernels(M, stages, q), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--prime', type=int, default=1000003)
    parser.add_argument('--triangle', type=int, default=0)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--edge', action='store_true')
    options = parser.parse_args()
    for graph in options.graphs:
        experiment(graph, options.prime, options.triangle, options.full, options.edge)
