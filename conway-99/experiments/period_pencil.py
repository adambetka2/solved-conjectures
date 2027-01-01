import argparse

import numpy as np
from flint import nmod_mat
from scipy import sparse

from sister_graphs import Graph, PRIME
from square_lifts import exponents


def equations(g):
    entries = []
    reps = []
    for k in g.reps:
        i, j, u, v = g.S[k]
        reps.extend(((i, j), (u, v)))
    tips = {}
    for i, j, k in g.tri:
        tips[i, j], tips[i, k], tips[j, k] = k, j, i
    seen = set()
    for e in g.E:
        if e not in seen:
            reps.append(e)
            seen.update(g.move(h, e) for h in g.H)
    assert len(seen) == len(g.E)
    n = len(g.S)
    for r, (a, b) in enumerate(reps):
        if (a, b) in g.ei:
            t = tips[a, b]
            terms = [(1, j, b) for j in g.nb[t]] + [(-1, j, a) for j in g.nb[t]]
            entries.extend(((r, n+a, 1), (r, n+b, -1)))
        else:
            terms = [(1, i, b) for i in g.nb[a]] + [(-1, a, i) for i in g.nb[b]]
        for w, x, y in terms:
            z = g.value(x, y)
            if z:
                entries.append((r, z[0], w))
    return sparse.csr_matrix((np.array([w for r, j, w in entries], int),
                              ([r for r, j, w in entries], [j for r, j, w in entries])),
                             shape=(len(reps), n+g.v))


def orbits(g):
    o, h = np.full(g.v, -1, int), np.full(g.v, -1, int)
    size = len(g.reps)
    for i in range(g.v):
        if o[i] < 0:
            for j, a in enumerate(g.H):
                o[a[i]], h[a[i]] = size, j
            size += 1
    assert size*len(g.H) == len(g.S)+g.v
    return np.r_[g.o, o], np.r_[g.h, h], size


def nullspace(M, q):
    if not M.shape[1]:
        return np.empty((0, 0), dtype=np.int64)
    a = nmod_mat((M % q).tolist(), q)
    k, dim = a.nullspace()
    assert a.rank()+dim == M.shape[1]
    if dim == 0:
        return np.empty((M.shape[1], 0), dtype=np.int64)
    B = np.array(k.tolist(), dtype=np.int64)[:, :dim]
    assert not np.any((M@B) % q)
    return B


def validate(g, P, q):
    x, y, u, v = np.array(g.S).T
    a, b, t = np.array(g.tri).T
    A = sparse.csr_matrix(g.A)
    for j in range(0, P.shape[1], 12):
        B = P[:, j:j+12]
        X = np.zeros((g.v, g.v, B.shape[1]), dtype=np.int64)
        X[x, y] = X[y, x] = X[u, v] = X[v, u] = B[:len(g.S)]
        f = (A@X.reshape(g.v, -1)).reshape(X.shape) % q
        assert np.array_equal(f, f.swapaxes(0, 1))
        assert not np.any(X.sum(axis=1) % q)
        alpha = B[len(g.S):]
        beta = (f[a, b]-alpha[a]-alpha[b]) % q
        assert np.array_equal((f[t, b]-alpha[t]-alpha[b]) % q, beta)
        assert np.array_equal((f[a, t]-alpha[a]-alpha[t]) % q, beta)


def period_blocks(g, q):
    w = pow(2, (q-1)//3, q)
    assert w != 1 and (w*w+w+1) % q == 0
    roots = np.array([1, w, w*w % q], dtype=np.int64)
    R = equations(g)
    o, h, size = orbits(g)
    for exponent in exponents(g.H):
        for c in ([exponent, (-exponent) % 3] if exponent.any() else [exponent]):
            scale = roots[c[h]]
            L = sparse.csr_matrix((scale, (np.arange(len(o)), o)), shape=(len(o), size))
            M = (R@L).toarray()
            if not c.any():
                center = np.zeros((2, size), dtype=np.int64)
                center[0, :len(g.reps)] = 1
                center[1, len(g.reps)] = 1
                M = np.vstack([M, center])
            basis = (L@nullspace(M, q)) % q
            if basis.shape[1]:
                assert not np.any((R@basis) % q)
                yield basis


def period_basis(g, q):
    P = np.hstack(list(period_blocks(g, q)))
    assert not np.any(P[:len(g.S)].sum(axis=0) % q)
    assert nmod_mat(P[:len(g.S)].tolist(), q).rank() == P.shape[1]
    validate(g, P, q)
    return P[:len(g.S)]


def probe(g, B, q):
    def column(a):
        res = np.zeros((g.v, B.shape[1]), dtype=np.int64)
        for i in range(g.v):
            t = g.value(i, a)
            if t:
                res[i] = B[t[0]]
        return (4*res-g.A@res) % q

    a, b = 0, int(g.nb[0][0])
    L, R = column(a), column(b)
    assert not np.any(L[a]) and not np.any(R[b]) and np.array_equal(L[b], R[a])
    assert not np.any((g.A@L+5*L) % q) and not np.any((g.A@R+5*R) % q)
    K = nullspace(L, q)

    def rank(A):
        return nmod_mat((A % q).tolist(), q).rank()

    def chains(length):
        rows, cols = L.shape
        M = np.zeros((rows*(length+1), cols*length), dtype=np.int64)
        for j in range(length):
            M[rows*j:rows*(j+1), cols*j:cols*(j+1)] = L
            M[rows*(j+1):rows*(j+2), cols*j:cols*(j+1)] = -R
        return M.shape[1]-rank(M)

    def reachable(U, V, length):
        W = np.zeros((g.v, 0), dtype=np.int64)
        for _ in range(length):
            step = nullspace(np.hstack([U, -W]), q)
            W = (V@step[:B.shape[1]]) % q
            yield W

    first = rank(np.hstack([L, (R@K) % q]))
    profile = [chains(j) for j in range(1, 6)]
    forward = list(reachable(L, R, 4))
    backward = list(reachable(R, L, 3))

    def overlap(U, V):
        return rank(U)+rank(V)-rank(np.hstack([U, V]))

    assert profile[0] == K.shape[1]-rank(forward[0])
    for j, W in enumerate(forward):
        assert profile[j+1] == profile[j]+profile[0]+overlap(W, backward[0])
    middle = overlap(forward[1], backward[2])
    assert profile[4] == profile[1]+profile[2]+middle
    unseen = np.eye(B.shape[1], dtype=np.int64)
    for vertex in range(g.v):
        if not unseen.shape[1]:
            break
        unseen = (unseen@nullspace((column(vertex)@unseen) % q, q)) % q
    return (a, b), B.shape[1], rank(L), first, rank(L+2*R), profile, middle, unseen.shape[1]


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("graphs", type=int, nargs="+", choices=(6, 7, 8))
    args.add_argument("--prime", type=int, choices=(PRIME, 65539), default=PRIME)
    opt = args.parse_args()
    for n in opt.graphs:
        graph = Graph(n)
        print(f"G{n}", opt.prime, *probe(graph, period_basis(graph, opt.prime), opt.prime), flush=True)
