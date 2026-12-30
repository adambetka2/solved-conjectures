import argparse

import numpy as np
from scipy import linalg, sparse

from sister_graphs import Graph


def weight_map(g, s):
    i,j,u,v = np.array(g.S).T
    a,b = np.r_[i,j,u,v], np.r_[j,i,v,u]
    c = np.ones(4*len(i), int)
    c[2*len(i):] = s
    return sparse.csr_matrix((c, (a*g.v+b, np.tile(np.arange(len(i)),4))), shape=(g.v*g.v,len(i)))


def equations(g, s):
    M = weight_map(g, s)
    I = sparse.eye(g.v, format='csr')
    L = sparse.kron(I, g.A, format='csr')@M
    R = sparse.kron(g.A, I, format='csr')@M
    K = L-s*R+(1-s)/2*M
    return K, L+(1-s)/2*M


def local(g, K, L, i, s):
    y = np.flatnonzero((g.A[i]==0) & (np.arange(g.v) != i))
    a = g.nb[i]
    B = g.A[np.ix_(y,y)]
    W = K[i*g.v+y]
    R = L[i*g.v+y]
    D = W-R
    H = s*((D@D.T).toarray()-(len(a)-2)*np.eye(len(y)))
    assert np.all(H >= 0) and np.all(H.sum(axis=1)==2)
    assert np.all(H*(1-B)==0) and not (D@R.T).nnz
    V = B+(1-s)/2*np.eye(len(y))
    assert np.array_equal((W@W.T).toarray(), V@V+(len(a)-2)*np.eye(len(y))+s*H)
    return W


def bound(M, col, full=False):
    a = M[:,col].toarray().ravel()
    Gram = (M@M.T).toarray()
    if full:
        y = linalg.lstsq(Gram,a,cond=1e-10,lapack_driver='gelsy')[0]
    else:
        Gram.flat[::len(a)+1] += 1e-7
        y = linalg.solve(Gram,a,assume_a='pos',check_finite=False)
    b = M.T@y
    b[col] -= 1
    return b@b


def run(i, s, count, full):
    g = Graph(i)
    rng = np.random.default_rng(42)
    K, L = equations(g,s)
    m = np.arange(g.v)
    stat = []
    for z in rng.choice(len(g.S),count,replace=False):
        a,b,u,v = sites = g.S[z]
        pole = [local(g,K,L,x,s) for x in sites]
        row = [L[x*g.v+np.array(g.nb[x])] for x in sites]
        mass = [sparse.csr_matrix(weight_map(g,s)[x*g.v+m].sum(axis=0)) for x in sites]
        one = bound(pole[0],z,full)
        pair = bound(sparse.vstack(pole[:2]),z,full)
        star = sparse.vstack(pole)
        four = bound(star,z,full)
        centered = bound(sparse.vstack([star, *mass]),z,full)
        silent = bound(sparse.vstack([star, *row]),z,full)
        stat.append([one,pair,four,centered,silent])
    print(i, s, ' '.join(f'{v:.5f}' for v in np.mean(stat,axis=0)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--count', type=int, default=1)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    for i in args.graphs:
        for s in (-1,1):
            run(i, s, args.count, args.full)
