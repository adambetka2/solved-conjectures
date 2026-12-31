import argparse
import time

import numpy as np
from flint import nmod_mat

from sister_graphs import Graph


def reduced(a):
    x = a.astype(np.float32, copy=False)
    return (x - 3 * np.rint(x * np.float32(1 / 3))).astype(np.int8)


def basis(a):
    b, d = nmod_mat((a % 3).tolist(), 3).nullspace()
    k = reduced(np.array(b.tolist(), dtype=np.int16)[:, :d])
    assert not np.any((a @ k) % 3)
    return k


def ternary_rank(a, block=256, kernel=False):
    return field_rank(a, 3, block, kernel)


def field_rank(a, prime, block=256, kernel=False):
    dt = a.dtype
    lim = prime // 2
    assert 1 <= block <= 1024 and prime % 2 and np.iinfo(dt).max >= lim
    assert -lim <= a.min() and a.max() <= lim
    largest = max(a.shape)*lim*lim+lim
    assert largest < 2**51
    ft = np.float32 if largest < 2**22 else np.float64

    def reduce(x):
        return (x - prime * np.rint(x / ft(prime))).astype(dt)

    rank = 0
    if kernel:
        n = a.shape[1]
        cols = np.arange(n)
        rng = np.random.default_rng(99)
        rng.shuffle(a)
        rng.shuffle(cols)
        for i in range(0, len(a), block):
            a[i:i+block] = a[i:i+block, cols]
        mat = a
    while min(a.shape):
        b = min(*a.shape, block)
        if not a[:b, :b].any():
            rows = np.flatnonzero(a.any(axis=1))
            if not len(rows):
                break
            ia = rows[0]
            ja = np.flatnonzero(a[ia])[0]
            a[[0, ia]] = a[[ia, 0]]
            if kernel:
                mat[:, [rank, rank+ja]] = mat[:, [rank+ja, rank]]
                cols[[rank, rank+ja]] = cols[[rank+ja, rank]]
            else:
                a[:, [0, ja]] = a[:, [ja, 0]]
        v = np.column_stack((a[:b, :b], np.eye(b, dtype=dt)))
        echelon = nmod_mat(v.tolist(), prime).rref()[0]
        u = reduce(np.array(echelon.tolist(), dtype=np.int64).astype(ft))
        r = int(u[:, :b].any(axis=1).sum())
        assert r
        pivots = np.argmax(u[:r, :b] != 0, axis=1)
        if r < b:
            perm = np.r_[pivots, np.setdiff1d(np.arange(b), pivots)]
            if kernel:
                mat[:, rank:rank+b] = mat[:, rank+perm]
                cols[rank:rank+b] = cols[rank+perm]
            else:
                a[:, :b] = a[:, perm]
        a[:b] = reduce(u[:, b:].astype(ft) @ a[:b].astype(ft))
        assert np.array_equal(a[:b, :r], np.eye(b, r, dtype=dt))
        top = a[:r, r:].astype(ft)
        for i in range(b, len(a), 256):
            rows = a[i:i+256]
            rows[:, r:] = reduce(rows[:, r:] - rows[:, :r].astype(ft) @ top)
        a = a[r:, r:]
        rank += r
    if not kernel:
        return rank
    q = np.zeros((n, n-rank), dtype=dt)
    q[rank:] = np.eye(n-rank, dtype=dt)
    for t in range(rank, 0, -block):
        i = max(t-block, 0)
        rhs = reduce(-mat[i:t, t:].astype(ft) @ q[t:].astype(ft))
        for j in range(t-i-1, -1, -1):
            q[i+j] = reduce(rhs[j]-mat[i+j, i+j+1:t].astype(ft) @ q[i+j+1:t].astype(ft))
    return q[np.argsort(cols)]


def test_rank():
    rng = np.random.default_rng(99)
    for m, n, k in [(29, 33, 6), (83, 91, 94), (197, 197, 137), (513, 400, 359), (529, 644, 405)]:
        a = reduced(rng.integers(-1, 2, (m, k)) @ rng.integers(-1, 2, (k, n)))
        a[:45, :26] = 0
        r = nmod_mat(a.tolist(), 3).rank()
        assert ternary_rank(a.copy(), 32) == r
        q = ternary_rank(a.copy(), 32, kernel=True)
        assert q.shape == (n, n-r)
        assert not reduced(a.astype(np.float32) @ q.astype(np.float32)).any()
        assert nmod_mat(q.tolist(), 3).rank() == n-r


def independent(a):
    w, r = nmod_mat((a.T % 3).tolist(), 3).rref()
    return np.argmax(np.asarray(w.tolist(), dtype=np.int8)[:r] != 0, axis=1)


def saturated(a, target):
    for _ in range(10):
        p = independent(a)
        if len(p) == target:
            return reduced(a[p])
        assert len(p) < target
        rel = basis(a.T)
        v = rel.T @ a
        assert not (v % 3).any()
        a = np.vstack((a[p], v // 3))
    raise RuntimeError("saturation failed")


def mixed(g):
    r, s = (4, -5) if g.d == 22 else (1, -2)
    d, f = (132, 110) if g.d == 22 else (4, 4)
    a = g.A
    eye = np.eye(g.v, dtype=np.int64)
    e = saturated(g.v * (a - s * eye) - (g.d - s), d)
    b = saturated(g.v * (a - r * eye) - (g.d - r), f)
    assert not ((a - r * eye) @ e.T % 3).any()
    assert not ((a - s * eye) @ b.T % 3).any()
    cross = basis(np.column_stack((e.T, b.T)))
    c = reduced(cross[:d].T.astype(np.int64) @ e)
    l = len(c)
    z = np.vstack((c, e, b))
    p = independent(z)
    assert np.array_equal(p[:l], np.arange(l)) and len(p) == d+f-l
    h = z[p].T
    i, j = np.triu_indices(len(p))
    mask = (i < l) | ((i < d) & (j >= d))
    assert mask.sum() == d*f-l*(l-1)//2
    return h, (i[mask], j[mask]), l


def conditions(g, h, thin, pairs=None):
    p, q = np.triu_indices(h.shape[1]) if pairs is None else pairs
    n = len(g.S) + (g.v + len(g.tri) if thin else 0)
    a = np.empty((n, len(p)), dtype=np.int8)
    def pair(i, j):
        b = h[i, :, None] * h[j, None, :]
        return b[:, p, q] + b[:, q, p]
    for k in range(0, len(g.S), 256):
        x, y, u, v = np.array(g.S[k:k+256]).T
        a[k:k+len(x)] = reduced(pair(x, y) + pair(u, v))
    if thin:
        k = len(g.S)
        a[k:k+g.v] = reduced(pair(np.arange(g.v), np.arange(g.v)))
        k += g.v
        for j in range(0, len(g.tri), 128):
            x, y, z = np.array(g.tri[j:j+128]).T
            a[k+j:k+j+len(x)] = reduced(pair(x, y) + pair(y, z) + pair(z, x))
    assert a.max() <= 1 and a.min() >= -1
    return a


def gradient_test(g, h, overlap):
    null = basis(g.A - g.d * np.eye(g.v, dtype=np.int64))
    a = reduced(g.A).astype(np.float32)
    a2 = reduced(a @ a).astype(np.float32)
    e = null.T.astype(np.float32)
    m = np.empty((len(e), g.v, g.v), dtype=np.int8)
    for i in range(0, len(e), 24):
        w = e[i:i+24, None, :]
        m[i:i+len(w)] = reduced(2*((a*w) @ a) - a2*w - a2*w.transpose(0, 2, 1))
    assert not np.diagonal(m, axis1=1, axis2=2).any()
    assert not reduced(a @ m - m).any()
    x, y, u, v = np.array(g.S).T
    assert not reduced(m[:, x, y] + m[:, u, v]).any()
    x, y, z = np.array(g.tri).T
    assert not reduced(m[:, x, y] + m[:, y, z] + m[:, z, x]).any()
    d = basis(h.T.astype(np.int64)).astype(np.float32)
    test = [reduced(d.T @ m).reshape(len(e), -1)]
    f = 132 if g.d == 22 else 4
    for p in (h[:, :f], np.hstack((h[:, :overlap], h[:, f:]))):
        o = basis(p.T.astype(np.int64)).astype(np.float32)
        test.append(reduced((o.T @ m) @ o).reshape(len(e), -1))
    c = np.hstack(test)
    r = ternary_rank(c.copy())
    q = ternary_rank(np.hstack((c, m[:, 0, :])))
    s = ternary_rank(m.reshape(len(e), -1).copy())
    edge = ternary_rank(np.hstack((c, m[:, x, y], m[:, y, z], m[:, z, x])))
    print(f"gradient dimension {s}, in mixed {s-r}, of those pinned {s-q}, edge-free {s-edge}")


def rank_test(a):
    rng = np.random.default_rng(7)
    rng.shuffle(a)
    perm = rng.permutation(a.shape[1])
    for i in range(0, len(a), 256):
        a[i:i+256] = a[i:i+256, perm]
    return ternary_rank(a)


def commutator_rows(g, a):
    p = {}
    for k, (x, y, u, v) in enumerate(g.S):
        p[x, y] = p[y, x] = p[u, v] = p[v, u] = k
    for k, (x, y, u, v) in enumerate(g.S):
        for j, (i, l) in enumerate(((x, y),(u, v))):
            for r in g.nb[i]:
                if (r, l) in p:
                    a[2*k+j, p[r,l]] += 1
            for r in g.nb[l]:
                if (i, r) in p:
                    a[2*k+j, p[i,r]] -= 1
    assert a.min() >= -1 and a.max() <= 1


def compare(g):
    h, pairs, overlap = mixed(g)
    n = len(g.S)
    print(f"G{g.n} {n} squares, {overlap} overlap")
    c = conditions(g, h, False, pairs)
    r = rank_test(c.copy())
    compatible = n-r
    print(f"{compatible} compatible, {len(pairs[0])-r} mixed nullity", flush=True)
    b = np.zeros((2*n+len(pairs[0]), n), dtype=np.int8)
    b[2*n:] = c.T
    del c
    commutator_rows(g, b[:2*n])
    print("assembled", b.shape, flush=True)
    r = rank_test(b)
    print("compatible and commuting", n-r, "commutator rank", compatible+r-n)


def residue_profile(g):
    h, pairs, overlap = mixed(g)
    a = conditions(g, h, True, pairs)
    k = ternary_rank(a, kernel=True)
    del a
    a = conditions(g, h, True, pairs)
    assert not reduced(a.astype(np.float32) @ k.astype(np.float32)).any()
    del a
    p, q = pairs
    d = h.shape[1]
    t = k.shape[1]
    z = np.zeros((d, d, t), dtype=np.int8)
    z[p, q] = k
    z = reduced(z + z.transpose(1, 0, 2))
    w = (h.astype(np.float32) @ z.reshape(d, d*t).astype(np.float32)).reshape(g.v, d, t)
    w = reduced((w.transpose(0, 2, 1) @ h.T.astype(np.float32)).transpose(0, 2, 1))
    print(f"overlap {overlap}, dimension {t}")

    def hidden(matrix):
        return t - ternary_rank(matrix.reshape(-1, t).copy()) if t else 0

    for tri in [g.tri[0], g.tri[len(g.tri)//2]]:
        x, y, _ = tri
        counts = [hidden(w[list(a)]) for a in [[x], [x, y], tri, g.nb[x]]]
        print(f"triangle {tri}, first, edge, triangle, full neighborhood {counts}")


def analyze(num, pins, thin, products, layers, gradients, edges):
    start = time.monotonic()
    g = Graph(num)
    b = g.A - (4 if g.d == 22 else 1) * np.eye(g.v, dtype=np.int64)
    if products:
        h, pairs, overlap = mixed(g)
        print(f"G{num} mixed, overlap {overlap}")
        if gradients:
            gradient_test(g, h, overlap)
    else:
        h = basis(np.vstack((b, np.eye(g.v, dtype=np.int64)[pins])))
        pairs = None
    a = conditions(g, h, thin, pairs)
    if edges:
        p, q = pairs if products else np.triu_indices(h.shape[1])
        edge = np.empty((len(g.E), len(p)), dtype=np.int8)
        for k in range(0, len(g.E), 128):
            x, y = np.array(g.E[k:k+128]).T
            edge[k:k+len(x)] = reduced(h[x][:, p]*h[y][:, q] + h[x][:, q]*h[y][:, p])
        a = np.vstack((a, edge))
    if pins and products:
        p, q = pairs
        extra = []
        for v in pins:
            extra.append(reduced(h[:, p] * h[v, q] + h[:, q] * h[v, p]))
        a = np.vstack((a, *extra))
    print(f"G{num} field 3, pins {pins}, thin {thin}, modes {h.shape[1]}, rows and columns {a.shape}", flush=True)
    if layers:
        p, q = pairs
        for label, mask in (("Sym U", q < overlap), ("U times H", p < overlap)):
            size = int(mask.sum())
            print(f"{label} width {size}, nullity {size-rank_test(a[:, mask].copy())}")
    r = rank_test(a)
    print(f"rank {r}, symmetric nullity {a.shape[1]-r}, {time.monotonic()-start:.1f} s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(9))
    parser.add_argument("--pins", type=int, nargs="*", default=[])
    parser.add_argument("--thin", action="store_true")
    parser.add_argument("--mixed", action="store_true")
    parser.add_argument("--layers", action="store_true")
    parser.add_argument("--gradients", action="store_true")
    parser.add_argument("--edges", action="store_true")
    parser.add_argument("--profile", action="store_true")
    parser.add_argument("--commutator", action="store_true")
    args = parser.parse_args()
    if args.layers or args.gradients:
        args.mixed = True
    test_rank()
    for graph in args.graphs:
        if args.profile:
            print(f"G{graph}")
            residue_profile(Graph(graph))
        elif args.commutator:
            compare(Graph(graph))
        else:
            analyze(graph, args.pins, args.thin, args.mixed, args.layers, args.gradients, args.edges)
