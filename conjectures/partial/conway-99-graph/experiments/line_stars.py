import argparse

import numpy as np
from flint import nmod_mat
from scipy import sparse

from neighbor_modes import kernel, mode_data, reduce
from period_pencil import PRIME, Graph, nullspace, period_blocks
from rational_surfaces import perimeter, triangle_maps
from square_residues import field_rank


def star_map(g, roots):
    terms = []
    i, j = np.triu_indices(11, 1)
    A = sparse.csr_matrix(2 * np.eye(g.v, dtype=np.int64) + g.A)
    a, b, u, v = np.array(g.S).T
    lookup = np.full((g.v, g.v), -1, dtype=np.int32)
    lookup[a, b] = lookup[b, a] = lookup[u, v] = lookup[v, u] = np.arange(len(a))
    indices = []
    for x in roots:
        T = np.asarray([[a for a in t if a != x] for t in g.tri if x in t])
        indices.append([g.edge(c, d) for c, d in T])
        L = T[i].repeat(2, axis=1).ravel()
        R = np.tile(T[j], (1, 2)).ravel()
        assert (lookup[L, R] >= 0).all()
        terms.append(L * g.v + R)
    pairs = np.hstack(terms)
    left, right = divmod(pairs, g.v)
    y, z = A[right].nonzero()
    col = lookup[left[y], z]
    use = col >= 0
    data = np.where(z == right[y], 2, 1)
    rows = np.arange(len(pairs))
    shape = (len(roots) * 55, len(a))
    values = sparse.csr_matrix((data[use], (y[use] // 4, col[use])), shape=shape)
    base = sparse.csr_matrix(
        (np.ones(len(rows), np.int64), (rows // 4, lookup[left, right])), shape=shape
    )
    return values, base, np.asarray(indices), i, j


def comparisons(g, X, f, q):
    a, b, u, v = np.array(g.S).T
    C = np.zeros((g.v, g.v, X.shape[1]), np.int64)
    C[a, b] = C[b, a] = C[u, v] = C[v, u] = X
    A = sparse.csr_matrix(g.A)
    W = (A @ C.reshape(g.v, -1)).reshape(C.shape)
    Y = (W + 2 * C)[a, b] % q
    V = (W + 2 * C)[u, v] % q
    k = nullspace(np.vstack([Y, V]), q).shape[1]
    L = np.zeros_like(C)
    i, j = np.array(g.E).T
    L[i, j] = L[j, i] = f
    D = np.vstack([L[a, u] - L[b, v], L[a, v] - L[b, u]])
    z = nullspace(D, q).shape[1]
    assert k == z
    return k


def rank(Y, q):
    Z = np.ascontiguousarray(Y.copy())
    rng = np.random.default_rng(42)
    rng.shuffle(Z)
    if max(Z.shape) < 750:
        return nmod_mat(Z.tolist(), q).rank()
    return field_rank(np.ascontiguousarray(Z[:, rng.permutation(Z.shape[1])]), q, 128)


def data(num, q):
    g = Graph(num)
    roots = list(dict.fromkeys([0, *g.nb[0], *range(g.v)]))[:32]
    seen = set()
    select = []
    for x in range(g.v):
        if x not in seen:
            select.append(x)
            seen.update(h[x] for h in g.H)
    D, R, indices, i, j = star_map(g, select + roots)
    n = len(select) * 55
    tri, _ = triangle_maps(g)
    P = perimeter(g)
    blocks = []
    total = np.zeros(6, dtype=np.int64)
    for M in period_blocks(g, q):
        k = nullspace(M[len(g.S) :], q)
        if not k.shape[1]:
            continue
        X = M[: len(g.S)] @ k % q
        f = P @ X % q
        a, b, c = f[tri.T]
        assert not ((a - b) % q).any() and not ((a - c) % q).any()
        Z = reduce(D @ X, q)
        h = f[indices]
        assert not (h.sum(axis=1) % q).any()
        correction = (h[:, i] + h[:, j]).reshape(Z.shape)
        K = reduce(9 * (R @ X) - 2 * correction, q)
        for U in [Z, K]:
            H = U.reshape(-1, len(i), U.shape[1])
            for t in range(11):
                assert not (H[:, (i == t) | (j == t)].sum(axis=1) % q).any()
        blocks.append(Z[n:])
        w = nullspace(Z[:n].astype(np.int64), q)
        joint = nullspace(np.vstack((K[:n], Z[:n])).astype(np.int64), q).shape[1]
        f0 = nullspace((6 * K[:n] - 9 * Z[:n]).astype(np.int64), q).shape[1]
        core = quiet = 0
        if w.shape[1]:
            J = X @ w % q
            H = f @ w % q
            quiet = nullspace(H, q).shape[1]
            core = comparisons(g, J, H, q)
        total += [X.shape[1], w.shape[1], core, quiet, joint, f0]
    M = np.hstack(blocks)
    print(
        num,
        "closed, invisible, zero core, quiet invisible, joint, projected",
        *total,
        flush=True,
    )
    values = []
    for t in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 20, 23, 29, 32]:
        left = M.shape[1] - rank(M[: len(i) * t], q)
        assert left >= total[1]
        values.append((t, left))
        if left == total[1]:
            break
    print(num, "remaining", values, flush=True)


def frames(num, q):
    g = Graph(num)
    T = np.array(g.tri)
    E, F, e, f, tab, points = mode_data(g, q)
    X = np.array([np.where((T == x).any(axis=1))[0] for x in points])
    a, b = np.triu_indices(11, 1)
    u = X[:, a].ravel()
    v = X[:, b].ravel()
    t0 = X.ravel()
    U = []
    m0, m1, m2, m3 = np.asarray(g.S)[g.reps].T
    for r, W, labels in [(4, E, e), (-5, F, f)]:
        H = W[T].sum(axis=1) % q
        i, j = np.triu_indices(len(labels))
        products = tab[labels[i], labels[j]]
        val = np.zeros(5, dtype=np.int64)
        for t in np.unique(products):
            l = i[products == t]
            s = j[products == t]

            def gram(V, a, b, l=l, s=s):
                return reduce(
                    V[np.ix_(a, l)] * V[np.ix_(b, s)]
                    + V[np.ix_(a, s)] * V[np.ix_(b, l)],
                    q,
                )

            C = gram(H, u, v)
            D = gram(H, t0, t0)
            n = len(l)
            sap = n - rank(C, q)
            A = reduce(
                27 * C
                - (r + 8)
                * (
                    D.reshape(len(points), 11, n)[:, a, :]
                    + D.reshape(len(points), 11, n)[:, b, :]
                ).reshape(C.shape),
                q,
            )
            U0 = kernel(A, q).astype(np.int64)
            if U0.size:
                d = gram(H, np.arange(len(T)), np.arange(len(T))) @ U0 % q
                S = np.array(g.tri).ravel()
                Z = np.zeros((g.v, d.shape[1]), np.int64)
                np.add.at(Z, S, d.repeat(3, axis=0))
                assert not (Z % q).any()
                assert not ((gram(W, np.arange(g.v), np.arange(g.v)) @ U0) % q).any()
                x, y, z = T.T
                for m, k in [(x, y), (y, z), (z, x)]:
                    assert not ((6 * (gram(W, m, k) @ U0) - d) % q).any()
                if r == -5:
                    sides = np.zeros((g.v, g.v, d.shape[1]), np.int64)
                    for m, k in [(x, y), (y, z), (z, x)]:
                        sides[m, k] = sides[k, m] = d
                    assert not ((sides[m0, m2] - sides[m1, m3]) % q).any()
                    assert not ((sides[m0, m3] - sides[m1, m2]) % q).any()
                    for p0, p1, p2, p3 in [(m0, m1, m2, m3), (m2, m3, m0, m1)]:
                        assert not (
                            (
                                18 * (gram(W, p0, p1) @ U0)
                                + sides[p0, p2]
                                + sides[p0, p3]
                            )
                            % q
                        ).any()
                d0 = rank(reduce(d, q), q)
                assert sap == U0.shape[1] - d0
                U.append((r, d))
            else:
                d0 = 0
                assert not sap
            del C, A, D
            near = gram(W, np.repeat(points, g.d), np.array(g.nb)[points].ravel())
            diag = gram(W, m0, m1) - gram(W, m2, m3)
            pure = n - rank(reduce(np.vstack((near, diag)), q), q)
            val += [n, sap, U0.shape[1], d0, pure]
        print(num, r, "full, SAP defect, adjusted, diagonal, pure", *val, flush=True)
    total = {r: sum(d.shape[1] for t, d in U if t == r) for r in [4, -5]}
    k = sum(total.values())
    h = rank(reduce(np.hstack([d for r, d in U]), q), q) if k else 0
    print(num, "joint diagonal constraint", k - h, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--prime", type=int, choices=(PRIME, 65539), default=65539)
    parser.add_argument("--frames", action="store_true")
    args = parser.parse_args()
    for graph in args.graphs:
        if args.frames:
            frames(graph, args.prime)
        else:
            data(graph, args.prime)
