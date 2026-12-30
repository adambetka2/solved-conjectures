import argparse

import numpy as np
from flint import nmod_mat
from scipy import sparse

from edge_readings import Graph, readings, exponents, Space
from outer_columns import mixed_blocks
from period_pencil import period_blocks


def linear(g, q):
    maps = readings(g)
    w = pow(2, (q-1)//3, q)
    assert w != 1 and (w*w+w+1) % q == 0
    roots = np.array([1, w, w*w % q], int)
    k = len(g.reps)
    val = 0
    for c in exponents(g.H):
        col = []
        for s in (1, -1):
            d = np.tile(roots[c[g.h]]*(g.s if s < 0 else 1), 4)
            d[2*len(g.S):] *= s
            L = sparse.csr_matrix((d, (np.arange(len(d)), np.tile(g.o, 4))), shape=(len(d), k))
            C = (maps[1]@L).toarray()
            lhs, rhs = [(M@L).toarray() for M in maps[3:5]]
            B = np.zeros_like(lhs)
            j = np.arange(k)
            B[2*j,j] = 1
            B[2*j+1,j] = s
            K = Space(k, q)
            K.restrict(C)
            H = Space(k, q)
            H.basis = K.basis.copy()
            col += [K.restrict(lhs-rhs), H.restrict(lhs+rhs+B)]
        val += np.array(col)*(2 if c.any() else 1)
    return val


def example(g, q, sign, rng):
    n = len(g.S)
    blocks = mixed_blocks(g, q) if sign == -1 else period_blocks(g, q)
    y = np.zeros(n, dtype=np.int64)
    for B in blocks:
        y = (y + B[:n]@rng.integers(q, size=B.shape[1])) % q
    a, b, u, v = np.array(g.S).T
    X = np.zeros_like(g.A, dtype=np.int64)
    X[a,b] = X[b,a] = y
    X[u,v] = X[v,u] = sign*y
    A = g.A
    assert not np.any((A@X-sign*X@A+(1-sign)//2*X) % q)
    return X


def operators(g, X, q):
    A = g.A
    nb = np.array(g.nb, dtype=np.int64)
    m = np.zeros(A.shape, dtype=np.int64)
    for i, j, k in g.tri:
        m[i,j] = m[j,i] = k
        m[k,j] = m[j,k] = i
        m[i,k] = m[k,i] = j
    U, T, W = [np.zeros_like(X) for _ in range(3)]
    for i, a in enumerate(nb):
        z = m[i,a]
        T[np.ix_(a,a)] += X[np.ix_(z,z)]
        U[np.ix_(a,a)] += X[np.ix_(z,a)]
        W[i] = (X[z[:,None,None],m[np.arange(g.v)[:,None],nb]]*A[a[:,None,None],nb]).sum(axis=(0,2))
    assert np.array_equal(T, T.T)
    assert np.array_equal(W, W.T)
    return np.array([X, A@X+X@A, T, U+U.T, W]) % q


def ranks(g, B, q):
    i,j,u,v = np.array(g.S).T
    B = np.moveaxis(B, 0, -1)
    def columns(*parts):
        X = np.vstack([M.reshape(-1, B.shape[2]) for M in parts]) % q
        reduced, r = nmod_mat(X.tolist(), q).rref()
        return r
    diagonal = B[np.arange(g.v),np.arange(g.v)]
    edge = B[g.A == 1]
    left = (sparse.csr_matrix(g.A) @ B.reshape(g.v,-1)).reshape(B.shape)
    right = left.swapaxes(0,1)
    return [columns(B), columns(diagonal,edge), columns(B[i,j]-B[u,v]), columns(B[i,j]+B[u,v]), columns(left-right), columns(left+right+B), columns(diagonal,edge,B[i,j]-B[u,v],left-right), columns(diagonal,edge,B[i,j]+B[u,v],left+right+B)]


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--prime', type=int, default=65539)
    parser.add_argument('--linear', action='store_true')
    args = parser.parse_args()
    q = args.prime
    rng = np.random.default_rng(42)
    for i in args.graphs:
        g = Graph(i)
        if args.linear:
            print(i, q, linear(g, q), flush=True)
        else:
            for s in (1,-1):
                X = example(g, q, s, rng)
                B = operators(g, X, q)
                print(i, q, s, ranks(g, B, q), flush=True)
