import argparse

import numpy as np
from flint import nmod_mat

from neighbor_modes import bases, reduce
from sister_graphs import Graph
from square_residues import field_rank


def representatives(g):
    pairs = []
    seen = set()
    for i in range(g.v):
        for j in range(i, g.v):
            if (i, j) not in seen:
                pairs.append((i, j))
                seen.update((min(x[i], x[j]), max(x[i], x[j])) for x in g.H)
    assert len(pairs) * len(g.H) == g.v * (g.v + 1) // 2
    return np.array(pairs).T


def dimensions(idx, p):
    g = Graph(idx)
    E, F, T = bases(g, p)
    i, j = representatives(g)
    R = 2 * g.A + np.eye(g.v, dtype=np.int64)
    D = R[i] * R[j]
    R0 = reduce(D @ E, p).astype(np.int64)
    R1 = reduce(D @ F, p).astype(np.int64)
    E1, E2 = E[i] + E[j], F[i] + F[j]
    diag = i == j
    near = diag | (g.A[i, j] > 0)
    total = []
    for c in np.unique(T):
        y, x = np.where(T == c)
        a = R0[:, x]
        b = R1[:, y]
        u = E1[:, x]
        v = E2[:, y]
        A = reduce(a * b, p)
        B = reduce(a * v + u * b, p)
        C = reduce(u * v, p)

        def rk(*xs):
            a = np.hstack(xs)
            rng = np.random.default_rng(42)
            rng.shuffle(a)
            if a.shape[0] < 400:
                return nmod_mat(a.tolist(), p).rank()
            return field_rank(
                np.ascontiguousarray(a[:, rng.permutation(a.shape[1])]), p, 144
            )

        def at(t, A=A, B=B, C=C):
            return reduce(A + t * B + t * t * C, p)

        m = len(x) - rk(at(4))
        k = len(x) - rk(at(2))
        piv, edge = nmod_mat(C[near].tolist(), p).rref()
        sel = np.argmax(np.array(piv.tolist())[:edge] != 0, axis=1)
        V = B[:, sel]
        c1 = rk(V)
        assert rk(B) == c1 == edge - k
        r = rk(A, C, V)
        loss = 2 * len(x) + c1 - m - k - r
        total.append(
            [m, k, edge, r, len(i) - r, loss, c1, rk(A, C), rk(at(4), V), rk(at(2), V)]
        )
    s = np.sum(total, axis=0)
    s[4] = g.v * (g.v + 1) // 2 - s[3]
    return s


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", nargs="*", type=int, choices=[1, 3, 4, 5, 6, 7, 8])
    parser.add_argument("--prime", type=int, choices=[65539, 65521], default=65539)
    args = parser.parse_args()
    print("G m k near all codim loss linear even four two")
    for idx in args.graphs or [1, 3, 4, 5, 6, 7, 8]:
        print(idx, *dimensions(idx, args.prime), flush=True)
