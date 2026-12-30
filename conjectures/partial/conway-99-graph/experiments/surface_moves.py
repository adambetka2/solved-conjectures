import argparse

import numpy as np
from scipy import sparse

from sister_graphs import build
from square_surfaces import Complex, binary_rank, incidence


def surfaces(g):
    squares = np.array(g.squares)
    pairs = squares.reshape(-1, 2)
    n = len(squares)
    x, y = pairs.T
    i, j = np.r_[x, y], np.r_[y, x]
    side = g.square[i[:, None], np.array(g.near)[j]]
    rows, k = np.nonzero(side >= 0)
    ti = np.full((g.v, g.v), -1, int)
    for t, (a, b, c) in enumerate(g.triangles):
        ti[a, b] = ti[b, c] = ti[c, a] = ti[b, a] = ti[c, b] = ti[a, c] = t+n
    cols = ti[squares[:, :2, None], squares[:, None, 2:]].reshape(n, 4)
    assert np.min(cols) >= n
    a = np.r_[rows % (2*n), np.arange(2*n).repeat(4)]
    b = np.r_[side[rows, k], np.repeat(cols, 2, axis=0).ravel()]
    Z = sparse.csr_matrix((np.ones(len(a), np.uint8), (a, b)), shape=(2*n, n+len(g.triangles)))
    Z.data %= 2
    Z.eliminate_zeros()
    return pairs, Z


def check_link(g, pairs, Z, x, avoid):
    labels = [i for i in g.near[x] if i not in avoid]
    good = [i for i in labels if not any(g.a[i, j] for j in avoid)]
    i, j = good[:2]
    b, d = [v for v in labels if v not in (i, j)][:2]
    a = next(v for v in labels if v not in (i, j, b, d) and not g.a[v, b] and not g.a[v, d])
    u, v = [next(t for t in g.near[a] if t != x and g.a[t, s]) for s in (b, d)]
    indices = {tuple(p): k for k, p in enumerate(pairs)}
    z = [indices[tuple(sorted((p, q)))] for p in (i, j) for q in (u, v)]
    delta = np.asarray(Z[z].sum(axis=0)).ravel() % 2
    faces = g.squares+g.triangles
    link = set()
    for k in np.flatnonzero(delta):
        f = faces[k]
        assert not avoid.intersection(f)
        if x in f:
            link.add(tuple(sorted(t for t in f if g.a[x, t])))
    assert link == {tuple(sorted((p, q))) for p in (i, j) for q in (b, d)}


def measure(index, full):
    A, _ = build(index)
    g = Complex(A)
    pairs, Z = surfaces(g)
    B = g.boundary()
    F = incidence(g.squares+g.triangles, g.v)
    s = np.zeros((len(F), 1), np.uint8)
    s[:len(g.squares)] = 1
    assert not np.any((Z @ sparse.csr_matrix(B)).data % 2)
    assert not np.any((Z@s) % 2)
    assert np.array_equal((Z@F) % 2, A[pairs[:, 0]] ^ A[pairs[:, 1]])
    avoid = set()
    for x in g.triangles[0]:
        check_link(g, pairs, Z, x, avoid)
        avoid.add(x)
    r = binary_rank(B)
    rw = binary_rank(np.hstack([B, F]))
    rs = binary_rank(np.hstack([B, F, s]))
    ra = binary_rank(A.astype(np.uint8))
    rz = binary_rank(Z[:, :len(g.squares)].toarray()) if full else None
    h = len(F)-rs-rz+ra if full else None
    return r, rw-r, rs-r, ra, rz, h


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    for index in args.graphs:
        print(f"G{index}", *measure(index, args.full), flush=True)
