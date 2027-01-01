import argparse

import numpy as np
from flint import nmod_mat
from scipy import sparse

from sister_graphs import Graph
from square_lifts import exponents


def representatives(g, pairs):
    seen = set()
    for e in pairs:
        if e not in seen:
            yield e
            seen.update(g.move(h, e) for h in g.H)


def readings(g):
    v = g.v
    s = np.array(g.S)[g.reps].reshape(-1, 2)
    a, b, u, w = np.array(g.S).T
    pos = np.r_[a, b, u, w]
    neg = np.r_[b, a, w, u]
    e = np.array(list(representatives(g, g.E)))
    z = np.array([i for i, j in representatives(g, [(x, x) for x in range(v)])])
    i, j = np.vstack([e, s]).T
    r = np.arange(len(pos))
    rows = sparse.csr_matrix((np.ones(len(r), int), (pos, r)), shape=(v, len(r)))[z]
    F = sparse.csr_matrix((np.ones(len(r), int), (pos*v + neg, r)), shape=(v*v, len(r)))
    A = sparse.csr_matrix(g.A)
    I = sparse.eye(v, format='csr', dtype=np.int64)
    def paired(B, C):
        p = sparse.hstack([B[i, k].multiply(C[j]) for k in range(v)], format='csr')
        return (p@F).tocsr()
    left = paired(A, I)
    right = paired(I, A)
    double = paired(A, A)
    n = len(e)
    assert n*len(g.H) == len(g.E)
    return rows, right[:n], double[:n], left[n:], right[n:], double[n:]


def character(g, maps, roots, c, q, sign, stream=False, modes=False):
    k = len(g.reps)
    coeff = np.tile(roots[c[g.h]]*(g.s if sign < 0 else 1), 4)
    coeff[2*len(g.S):] *= sign
    L = sparse.csr_matrix((coeff, (np.arange(len(coeff)), np.tile(g.o, 4))), shape=(len(coeff), k))
    if stream:
        R, C, O = [(M@L).toarray() % q for M in maps[:3]]
        def parts(mp):
            return ((mp[::2]@L).toarray() % q, (mp[1::2]@L).toarray() % q)
        lhs1, lhs2 = parts(maps[3])
        rhs1, rhs2 = parts(maps[4])
        eq = np.vstack([lhs1+rhs1, lhs2+rhs2])
        ix = np.arange(k)
        eq[ix,ix] += 1
        eq[k+ix,ix] -= 1
        P = (lhs1 + rhs1 - lhs2 - rhs2) % q
        del lhs1, lhs2, rhs1, rhs2
        both1, both2 = parts(maps[5])
        data = R, C, O, P, (both1-both2) % q, eq % q
        if modes:
            r = 1 if g.v == 9 else 4
            N = np.vstack([both1,both2]) - r*eq
            N[ix, ix] += r*(r+1)
            N[k+ix, ix] -= r*(r+1)
            return (*data, N % q)
        return data
    R, C, O, lhs, rhs, both = [(M@L).toarray() % q for M in maps]
    def mat(a):
        return nmod_mat((a % q).tolist(), q)
    def project(a):
        return mat(a[::2] + sign*a[1::2])
    if sign == -1:
        eq = lhs + rhs + np.repeat(np.eye(k, dtype=int), 2, axis=0)*np.tile([1,-1], k)[:, None]
    else:
        eq = lhs - rhs
    P, D = project(lhs + rhs), project(both)
    return mat(R), mat(C), mat(O if sign < 0 else O+C), P, D, mat(eq)


def append(B, K):
    out = nmod_mat(B.nrows()+K.nrows(), B.ncols(), B.entries()+K.entries(), B.modulus())
    return out


def layers(R, C, O, P, D, eq, depth):
    k = R.ncols()
    T = P+2*D
    def measure(steps):
        M = R
        for X in steps:
            M = append(M, X)
        return k-M.rank(), k-append(M, C).rank()
    layer = []
    W = O
    rec = [measure([])]
    for j in range(depth):
        layer.append(W)
        rec.append(measure(layer))
        W = W*T
    rec.append(measure([eq]))
    return np.array(rec, int).T


def branches(R, C, O, P, D, eq):
    k = R.ncols()
    wave = [O]
    M = R
    vals = [k-M.rank()]
    for j in range(3):
        for X in wave:
            M = append(M, X)
            vals.append(k-M.rank())
        if j != 2:
            wave = [X*B for X in wave for B in (P,D)]
    vals.append(k-eq.rank())
    assert k-append(M,eq).rank() == vals[-1]
    return np.array(vals, int)


def product(A, B, q):
    assert A.shape[1]*(q-1)**2 < 2**52
    a = np.ascontiguousarray(A, dtype=np.float64)
    b = np.ascontiguousarray(B, dtype=np.float64)
    ans = (a @ b).astype(np.int64) % q
    v = np.arange(B.shape[1], dtype=np.int64) % q
    assert np.array_equal((ans @ v) % q, (A @ ((B @ v) % q)) % q)
    return ans


class Space:
    def __init__(self, k, q):
        self.basis = np.eye(k, dtype=np.int64)
        self.q = q

    def restrict(self, X):
        for start in range(0, len(X), 144):
            if not self.dim():
                break
            block = X[start:start+144]
            B = product(block, self.basis, self.q)
            echelon, r = nmod_mat(B.tolist(), self.q).rref()
            if r:
                E = np.array(echelon.tolist()[:r], dtype=np.int64)
                piv = np.argmax(E != 0, axis=1)
                assert np.array_equal(E[:,piv], np.eye(r, dtype=np.int64))
                free = np.delete(np.arange(E.shape[1]), piv)
                cut = product(self.basis[:,piv], E[:,free], self.q)
                self.basis = np.ascontiguousarray((self.basis[:,free] - cut) % self.q)
        return self.dim()

    def dim(self):
        return self.basis.shape[1]


def wave_test(R, C, O, P, D, eq, q):
    k = R.shape[1]
    normal, hidden, full = [Space(k, q) for _ in range(3)]
    hidden.restrict(C)
    wave = [O]
    vals = [(normal.restrict(R), hidden.restrict(R))]
    for j in range(3):
        for X in wave:
            vals.append((normal.restrict(X), hidden.restrict(X)))
        if j != 2:
            wave = [product(X, B, q) for X in wave for B in (P,D)]
    r = full.restrict(eq)
    assert normal.restrict(eq) == r
    vals.append((r, full.restrict(C)))
    assert full.dim() == hidden.restrict(eq)
    return np.array(vals, int).T


def mode_test(R, C, O, P, D, eq, N, q):
    k = R.shape[1]
    normal, hidden, full = [Space(k, q) for _ in range(3)]
    hidden.restrict(C)
    def step(M):
        return normal.restrict(M), hidden.restrict(M)
    t = P.copy()
    diag = np.arange(k)
    t[diag, diag] += 2
    t %= q
    v = [step(R),step(O),step(N),step(product(O,t,q))]
    alt, quiet = Space(k, q), Space(k, q)
    alt.basis = normal.basis.copy()
    quiet.basis = hidden.basis.copy()
    first = O
    O = product(O,t,q)
    for _ in range(3):
        O = product(O,t,q)
        v.append((alt.restrict(O),quiet.restrict(O)))
    def step_power(space, count):
        Y = space.basis
        for _ in range(count):
            Y = product(t,Y,q)
        reduced = Space(space.dim(),q)
        reduced.restrict(product(N,Y,q))
        space.basis = product(space.basis,reduced.basis,q)
        return space.dim()
    O = product(first,t,q)
    for i in range(1,4):
        if i > 1:
            v.append(step(O))
        v.append((step_power(normal,i),step_power(hidden,i)))
        O = product(O,t,q)
    r = full.restrict(eq)
    assert normal.restrict(eq) == alt.restrict(eq) == r
    v.append((r,full.restrict(C)))
    assert full.dim() == hidden.restrict(eq) == quiet.restrict(eq)
    return np.array(v,int).T


def experiment(i, depth, q, branch, stream, modes=False, reverse=False):
    modes = modes or reverse
    stream = stream or modes
    g = Graph(i)
    w = pow(2, (q-1)//3, q)
    assert w != 1 and (w*w+w+1) % q == 0
    roots = np.array([1, w, w*w % q], int)
    maps = readings(g)
    ans = None
    for c in exponents(g.H):
        data = []
        for sign in ([-1] if branch or stream else [-1,1]):
            block = character(g, maps, roots, c, q, sign, stream, modes)
            if modes:
                if reverse:
                    u = 3 if g.v == 9 else 9
                    block = (*block[:-1],(block[-1]+u*block[-2])%q)
                data.append(mode_test(*block,q))
            elif stream:
                data.append(wave_test(*block, q))
            else:
                data.append(branches(*block) if branch else layers(*block, depth))
            del block
        chunk = np.vstack(data)*(2 if c.any() else 1)
        ans = chunk if ans is None else ans + chunk
    print(i, q, ans.tolist(), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--depth', type=int, default=7)
    parser.add_argument('--prime', type=int, default=1000003)
    parser.add_argument('--branch', action='store_true')
    parser.add_argument('--stream', action='store_true')
    parser.add_argument('--modes', action='store_true')
    parser.add_argument('--reverse', action='store_true')
    args = parser.parse_args()
    for graph in args.graphs:
        experiment(graph, args.depth, args.prime, args.branch, args.stream, args.modes, args.reverse)
