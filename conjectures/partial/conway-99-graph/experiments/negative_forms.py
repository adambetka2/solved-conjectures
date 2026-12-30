import sys
import time

import numpy as np
import scipy.sparse as sp

from sister_graphs import Graph


def run(n):
    t0=time.time(); g=Graph(n); v=g.v; r={22:4,4:1}[g.d]; A=g.A.astype(float)
    basis=list(g.blocks(1)); N=len(g.S)
    C=g.apply(sp.identity(N).tocsr(),basis); R=np.hstack([C.real,C.imag]) if np.iscomplexobj(C) else C
    U,S_,_=np.linalg.svd(R,full_matrices=False); C=U[:,S_>1e-8]; dim=C.shape[1]
    E=len(g.E); 
    X=np.array([s[0] for s in g.S]);Y=np.array([s[1] for s in g.S]);P=np.array([s[2] for s in g.S]);W=np.array([s[3] for s in g.S])
    w,Vv=np.linalg.eigh(A); Up=Vv[:,np.abs(w-r)<1e-6];
    rng=np.random.default_rng(0)
    m_s=v+E+dim+50
    J=m_s; pa=Up@rng.standard_normal((Up.shape[1],J)); qa=Up@rng.standard_normal((Up.shape[1],J))
    sq=(pa[X]*qa[Y]+pa[Y]*qa[X]+pa[P]*qa[W]+pa[W]*qa[P])
    MC=(sq.T@C)
    e0=np.array([i for i,j in g.E]); e1=np.array([j for i,j in g.E])
    MZ=(2*r+1)*np.vstack([pa*qa, pa[e0]*qa[e1]+pa[e1]*qa[e0]]).T
    inc=np.zeros((v,v+E)); inc[np.arange(v),np.arange(v)]=1; inc[e0,v+np.arange(E)]=1; inc[e1,v+np.arange(E)]=1
    _,sv,vt=np.linalg.svd(inc,full_matrices=True); K=vt[(sv>1e-9).sum():].T
    M=np.hstack([MC,MZ@K])
    G=M.T@M; ev=np.linalg.eigvalsh(G); null=(ev<1e-9*ev[-1]).sum()
    K2=np.zeros((v+len(g.tri),E))
    for (x,y),t in g.ei.items(): K2[x,t]=K2[y,t]=1
    for i,(x,y,z) in enumerate(g.tri): K2[v+i,[g.edge(x,y),g.edge(y,z),g.edge(x,z)]]=1
    thin=(np.linalg.eigvalsh(K2.T@K2)<1e-8).sum()
    print(f"G{n} dimC={dim} thin={thin} p={dim-thin-1} negative equal forms (incl projector)={null-thin} gap {ev[null-1]/ev[-1]:.1e} {ev[null]/ev[-1]:.1e} {time.time()-t0:.0f}s",flush=True)
for n in map(int,sys.argv[1:]): run(n)
