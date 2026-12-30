import argparse

import numpy as np
from flint import nmod_mat

from sister_graphs import Graph
from square_lifts import exponents


def pairs(g):
    v = g.v
    i,j = np.triu_indices(v)
    index = np.full((v,v), -1, dtype=int)
    index[i,j] = index[j,i] = np.arange(len(i))
    seen = np.zeros(len(i), dtype=bool)
    orbits = []
    for k in range(len(i)):
        if not seen[k]:
            row = [index[h[i[k]],h[j[k]]] for h in g.H]
            seen[row] = True
            orbits.append(row)
    ids = np.array(orbits)
    assert np.array_equal(np.sort(ids.ravel()),np.arange(len(i)))
    reps = ids[:,0]
    return i[reps], j[reps], i[ids], j[ids]


def cubes(g, a, b, t):
    U = 2*g.A+t*np.eye(g.v,dtype=np.int64)
    Z = (U[a]*U[b])@U
    assert np.array_equal(Z.sum(axis=1), (2*g.d+t)*((U[a]*U[b]).sum(axis=1)))
    return Z


def coefficients(g, t, a, b, i, j):
    V = cubes(g,a,b,t)
    vals = V[:,i]*V[:,j]
    vals *= 1+(i!=j)
    off = 32*((t-1)**2-(4*g.d-7))
    k = np.arange(len(a))
    vals[k,k,0] += off
    return vals


def test(g, q, diag):
    a,b,i,j = pairs(g)
    n = len(a)
    w = pow(2,(q-1)//3,q)
    assert w != 1 and (w*w+w+1)%q == 0
    roots = np.array([1,w,w*w%q],dtype=np.int64)
    M = coefficients(g,1,a,b,i,j)
    if diag:
        B = coefficients(g,5,a,b,i,j)
        C = coefficients(g,6,a,b,i,j)
    count = 0
    for c in exponents(g.H):
        def fold(K):
            z = (K@roots[c])%q
            return nmod_mat(z.tolist(),q)
        X = fold(M)
        d = n-X.rank()
        if diag:
            Y = fold(B)
            Z = fold(C)
            Q,r = Y.nullspace()
            p = n-Z.rank()
            assert r == p, (r,p)
            both = r-(Z*Q).rank()
            joint = r-nmod_mat((Z*Q).tolist()+(X*Q).tolist(),q).rank()
            assert both == joint
            assert d == n-(X*X).rank(), (d,n-(X*X).rank())
            count = count+np.array([d,r,both])*(2 if c.any() else 1)
        else:
            count += d*(2 if c.any() else 1)
    return count


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--prime', type=int, default=65539)
    parser.add_argument('--moving', action='store_true')
    args = parser.parse_args()
    for i in args.graphs:
        g = Graph(i)
        print(i, args.prime, test(g, args.prime, args.moving), flush=True)
