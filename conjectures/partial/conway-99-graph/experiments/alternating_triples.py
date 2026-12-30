import argparse

import numpy as np
from scipy import sparse

from period_pencil import nullspace
from sister_graphs import Graph
from square_lifts import exponents


def pair_action(g, c, q):
    r = len(g.tri)
    w = pow(2,(q-1)//3,q)
    assert w != 1 and (w*w+w+1)%q == 0
    roots = np.array([1,w,w*w%q],dtype=np.int64)
    index = {x:i for i,x in enumerate(g.tri)}
    T = np.array(g.tri)
    moves = np.array(g.H)[:,T]
    perm = np.array([[index[tuple(z)] for z in row] for row in np.sort(moves,axis=2)])
    a,b,d = moves.transpose(2,0,1)
    sign = np.sign((a-b)*(b-d)*(d-a))
    ids = np.full((r,r),-1,dtype=int)
    coeff = np.zeros_like(ids)
    m = 0
    for i in range(r):
        for j in np.flatnonzero(ids[i,i+1:]<0)+i+1:
            if ids[i,j]!=-1:
                continue
            u,v = perm[:,i],perm[:,j]
            f = roots[c]*sign[:,i]*sign[:,j]
            ids[u,v] = ids[v,u] = -2
            if (f[(u==i)&(v==j)]!=1).any():
                continue
            assert not ((u==j)&(v==i)).any()
            ids[u,v] = ids[v,u] = m
            coeff[u,v] = f
            coeff[v,u] = -f
            assert np.array_equal(coeff[u,v], f)
            m += 1
    return ids, coeff, m


def readings(g, c, q):
    ids, coeff, m = pair_action(g,c,q)
    i = 0
    assert len({int(h[i]) for h in g.H}) == g.v
    shifts = np.argsort(np.array(g.H)[:,i])
    group = np.array(g.H)[shifts]
    trans = np.argsort(group,axis=1)
    j,k = np.triu_indices(g.v,1)
    allowed = (j>0)&(g.A[i,j]+g.A[i,k]+g.A[j,k]<=1)
    j,k = j[allowed],k[allowed]
    def code(a,b):
        return np.minimum(a,b)*g.v+np.maximum(a,b)
    keep = (code(j,k)<=code(trans[j,i],trans[j,k]))&(code(j,k)<=code(trans[k,i],trans[k,j]))
    j,k = j[keep],k[keep]
    edge = g.A[i,j]+g.A[i,k]+g.A[j,k]>0
    U = g.rotations().tocsr()
    U.eliminate_zeros()
    assert np.all(np.diff(U.indptr)==4)
    a,b,u,v = np.array(g.S).T
    t = np.full_like(g.A,-1,dtype=np.int64)
    s = np.zeros_like(t)
    t[a,b] = t[b,a] = t[u,v] = t[v,u] = np.arange(len(a))
    s[a,b] = s[b,a] = 1
    s[u,v] = s[v,u] = -1
    def entries(x,y):
        return (U.indices.reshape(-1,4)[t[x,y]],
                U.data.reshape(-1,4)[t[x,y]]*s[x,y,None])
    def bracket(left,right):
        x,w = left
        y,z = right
        col = ids[x[:,:,None],y[:,None,:]]
        val = coeff[x[:,:,None],y[:,None,:]]*w[:,:,None]*z[:,None,:]
        row = np.broadcast_to(np.arange(len(j))[:,None,None],col.shape)
        mask = col>=0
        return sparse.csr_matrix((val[mask],(row[mask],col[mask])),shape=(len(j),m))
    d,e,f = entries(i,j), entries(j,k), entries(k,i)
    return (bracket(d,f)+bracket(e,d)+bracket(f,e)), edge


def run(i, q, count):
    g = Graph(i)
    if i == 0:
        u = np.arange(9)
        g.H = [3*((u//3+x)%3)+(u+y)%3 for x in range(3) for y in range(3)]
    H = np.array(g.H)
    directions = [(a,b) for z,a,b in g.tri if z == 0]
    cells = np.argsort(H[:,0])[[a for a,b in directions]]
    done = set()
    for c in exponents(g.H):
        d = (c[cells]==0).sum()
        if d in done:
            continue
        if len(done)>=count:
            break
        done.add(d)
        raw = d*(d-1)//2 if not c.any() else len(directions)*d
        K, edge = readings(g,c,q)
        L = K[edge].toarray()
        B = nullspace(L,q)
        dim = B.shape[1]
        U = K[~edge]
        for j in range(0,U.shape[0],1000):
            if not B.shape[1]:
                break
            B = B@nullspace(U[j:j+1000]@B,q) % q
        print(i, q, d, K.shape, K.shape[1]-dim, B.shape[1], raw, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('graphs', type=int, nargs='+', choices=(0,1))
    parser.add_argument('--prime', type=int, default=65539)
    parser.add_argument('--count', type=int, default=3)
    args = parser.parse_args()
    for i in args.graphs:
        run(i,args.prime,args.count)
