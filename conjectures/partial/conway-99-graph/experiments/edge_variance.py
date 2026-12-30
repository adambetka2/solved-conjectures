import argparse

import numpy as np
from scipy import sparse

from edge_readings import representatives
from sister_graphs import Graph


def measurements(n):
    g = Graph(n)
    v, d, N, E = g.v, g.d, len(g.S), len(g.E)
    A = g.A.astype(float)
    reps = np.array([g.edge(i,j) for i,j in representatives(g,g.E)])
    h = len(g.H)
    assert h*len(reps) == E
    e, f = np.array(g.E).T
    i,j,k,l = np.array(g.S).T
    rows = np.zeros((v, E))
    rows[e,np.arange(E)] = rows[f,np.arange(E)] = 1
    tri = np.zeros((len(g.tri),E))
    for t,(a,b,c) in enumerate(g.tri):
        tri[t,[g.edge(a,b),g.edge(a,c),g.edge(b,c)]] = 1
    stars = rows-(rows@tri.T)@tri/3
    theta = np.eye(E)-tri.T@tri/3-stars.T@np.linalg.pinv(stars@stars.T)@stars
    ii = np.tile(np.arange(N),4)
    V = sparse.csr_matrix((np.repeat([1.,1.,-1.,-1.],N)/2,(np.r_[i,j,k,l],ii)),shape=(v,N))
    gram = np.linalg.pinv((V@V.T).toarray())
    def anti(R):
        return R[:,i,j]-R[:,k,l]
    def lift(x):
        S = np.zeros((x.shape[1],v,v))
        S[:,i,j] = S[:,j,i] = x.T/2
        S[:,k,l] = S[:,l,k] = -x.T/2
        return S
    def edge(z):
        W = np.zeros((z.shape[1],v,v))
        W[:,e,f] = W[:,f,e] = z.T/np.sqrt(2)
        return W
    def center(x):
        return x-V.T@(gram@(V@x))
    def shift(R):
        AR = A@R
        return R+AR+AR.transpose(0,2,1)
    def sq(X):
        return np.vdot(X,X)
    ans = []
    for sel in np.array_split(reps,(len(reps)+63)//64):
        Z = edge(theta[:,sel])
        LZ = shift(Z)
        U = shift(LZ)/2
        G = theta@(np.sqrt(2)*U[:,e,f].T)
        X = anti(U).T
        B = center(X)
        R = lift(B)
        LR = shift(R)
        TB = anti(LR).T
        J = A@R@A
        D = theta@(np.sqrt(2)*J[:,e,f].T)
        u = (d-2)/2
        assert np.allclose(V@B,0)
        assert np.allclose(V@TB,0)
        ans.append([sq(Z),sq(LZ)/2,sq(G),sq(B),sq(D),np.vdot(D,G),sq(LR)/2,sq(TB)/2,
                    sq(X-B),sq(LR-u*LZ-lift(TB))/2])
    t,g1,g2,b1,b2,gd,r,s,m,y = np.sum(ans,axis=0)*h
    assert np.isclose(r-2*u*b1+u*u*g1-s,y)
    print(n, 'thin', round(t), 'trG', round(g1,3),'trG2',round(g2,3),'trD',round(b1,3),
          'trD2',round(b2,3),'trGD',round(gd,3),'centering',round(m,3))
    print(n,'third ratios', np.round([r/b1,b1/g1,s/b1,y/b1,b2/gd],4))


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('graphs',type=int,nargs='+')
    for num in args.parse_args().graphs:
        measurements(num)
