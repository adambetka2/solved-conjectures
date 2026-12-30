import argparse

import numpy as np

from edge_readings import Graph, representatives, exponents, product
from period_pencil import period_blocks, nullspace


def fields(g,q):
    blocks = list(period_blocks(g,q))
    n = len(g.S)
    cols = np.hstack([B[:n] for B in blocks])
    sq = np.full(g.A.shape,-1,dtype=int)
    signed = np.zeros(g.A.shape,dtype=int)
    a,b,u,v = np.array(g.S).T
    sq[a,b] = sq[b,a] = sq[u,v] = sq[v,u] = np.arange(n)
    signed[a,b] = signed[b,a] = 1
    signed[u,v] = signed[v,u] = -1
    H = np.array(g.H)
    chars = []
    for B in blocks:
        x = np.flatnonzero(B[:n,0])[0]
        ch = (B[sq[H[:,a[x]],H[:,b[x]]],0]*pow(int(B[x,0]),-1,q))%q
        assert np.all(ch**3%q==1)
        chars.extend([ch]*B.shape[1])
    return sq, signed, cols, np.array(chars).T


def lines(g):
    idx = {x:i for i,x in enumerate(g.tri)}
    H = np.array(g.H)
    rot = g.rotations().tocsr()
    rot.eliminate_zeros()
    domain = rot.tocsc()
    assert np.all(np.diff(rot.indptr)==4)
    h = np.full(len(g.tri),-1,dtype=int)
    sign, owner = np.zeros_like(h), np.zeros_like(h)
    reps = []
    for i,T in enumerate(g.tri):
        if h[i]>=0:
            continue
        moved = H[:,list(T)]
        a,b,d = moved.T
        s = np.sign((a-b)*(b-d)*(d-a))
        t = np.array([idx[tuple(row)] for row in np.sort(moved,axis=1)])
        h[t] = np.arange(len(g.H))
        sign[t] = s
        owner[t] = len(reps)
        reps.append((i,np.flatnonzero(t==i),domain.indices[domain.indptr[i]:domain.indptr[i+1]]))
    return h,sign,owner,reps,rot.indices.reshape(-1,4),rot.data.reshape(-1,4)


def triples(g,sq,sgn):
    edges = np.array(list(representatives(g,g.E)))
    i,j = edges.T
    z,k = np.where(g.A[i]+g.A[j]==0)
    x,y = i[z],j[z]
    assert np.all(sq[x,k]>=0) and np.all(sq[y,k]>=0)
    order = np.random.default_rng(42).permutation(len(k))
    return np.array([sq[x,k],sq[y,k],sgn[x,k],sgn[y,k]])[:,order]


def matrices(g, q, ch, points, data):
    h, sign, owner, reps, face, val = data
    X, chars = points
    local = ch[:,None]*(chars**2%q)%q
    sizes = [0]
    params = []
    dim = 0
    for i,H,visible in reps:
        idx = np.flatnonzero(np.all(local[H]==1,axis=0))
        dim += len(idx)
        P = nullspace(X[np.ix_(visible,idx)],q)
        params.append((idx,P))
        sizes.append(sizes[-1]+P.shape[1])
    def rows(triples):
        a,b,u,v = triples
        W = np.zeros((len(a),sizes[-1]),dtype=np.int64)
        for A,B,scale in [(a,b,u),(b,a,-v)]:
            f = face[A]
            o = owner[f]
            co = val[A]*scale[:,None]*sign[f]
            for t,(idx,P) in enumerate(params):
                if not P.shape[1]:
                    continue
                r,k = np.where(o==t)
                z = X[np.ix_(B[r],idx)]*local[np.ix_(h[f[r,k]],idx)] % q
                y = product(z,P,q)*co[r,k,None]
                np.add.at(W[:,sizes[t]:sizes[t+1]],r,y)
        return W%q
    return dim, sizes[-1], rows


def reading(g, q, count):
    sq, sgn, X, chars = fields(g,q)
    data = lines(g)
    tests = triples(g,sq,sgn)
    w = pow(2,(q-1)//3,q)
    roots = np.array([1,w,w*w%q],dtype=np.int64)
    all_dim = all_loss = 0
    for n,c in enumerate(exponents(g.H)):
        if n>=count:
            return
        d,e,mat = matrices(g,q,roots[c],(X,chars),data)
        L = None
        left = e
        for start in range(0,tests.shape[1],max(e+50,1000)):
            if not left:
                break
            K = mat(tests[:,start:start+max(e+50,1000)])
            B = nullspace(K if L is None else product(K,L,q),q)
            L = B if L is None else product(L,B,q)
            left = L.shape[1]
        print(g.n, q, n, X.shape[1], d, d-e, left, flush=True)
        all_dim += (2 if c.any() else 1)*d
        all_loss += (2 if c.any() else 1)*left
    assert all_dim == len(g.tri)*X.shape[1]
    print('full',g.n,q,all_dim,all_loss,flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+')
    parser.add_argument('--prime', type=int, default=65539)
    parser.add_argument('--count', type=int, default=1)
    args = parser.parse_args()
    for i in args.graphs:
        reading(Graph(i),args.prime,args.count)
