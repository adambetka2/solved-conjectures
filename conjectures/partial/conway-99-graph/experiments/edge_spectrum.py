import numpy as np
from sister_graphs import Graph
for n in range(0,9):
    g=Graph(n); N=len(g.E); h=np.zeros((N,N))
    for x,y,u,w in g.S:
        e=g.edge
        for a,b in ((e(x,u),e(y,w)),(e(u,y),e(w,x))): h[a,b]+=1; h[b,a]+=1
    K=np.zeros((g.v+len(g.tri),N))
    for (a,b),t in g.ei.items(): K[a,t]=K[b,t]=1
    for a,(x,y,z) in enumerate(g.tri): K[g.v+a,[g.edge(x,y),g.edge(y,z),g.edge(x,z)]]=1
    w,U=np.linalg.eigh(K.T@K); T=U[:,w<1e-8]
    ev=np.linalg.eigvalsh(T.T@h@T); full=np.linalg.eigvalsh(h)
    K2=h@h-np.diag(np.diag(h@h)); d=h[0].sum(); K3=h@K2-(d-1)*h
    m4=np.trace(h@h@h@h)/N; pr=np.trace(h@h@h)/6
    print(f"G{n} thin {T.shape[1]} deg {d:.0f} bound {-(d-1):.0f} thin h in [{ev[0]:.3f},{ev[-1]:.3f}] full h in [{full[0]:.3f},{full[-2]:.3f}] tr h3/6 {pr:.0f} trh4/N {m4:.1f} K2max {K2.max():.0f} avg mult K2 {(K2**2).sum()/K2.sum():.2f} K3 {(K3**2).sum()/K3.sum():.2f} (mean {K3.sum()/N/N:.2f}) K3max {K3.max():.0f}",flush=True)
for n in (1,3,4,5,6,7,8):
    g=Graph(n); A=g.A; k=g.d; c=(k-3)/(k-2); need=-(4*c**3-3*c)*(k-2); lows=[]; traces=[]
    for x in range(0,g.v,max(1,g.v//40)):
        N=list(map(int,g.nb[x])); pos={a:i for i,a in enumerate(N)}; mate={a:int(np.intersect1d(g.nb[x],g.nb[a])[0]) for a in N}
        lab={}
        for s in range(g.v):
            if s!=x and not A[x,s]:
                a,b=(int(t) for t in np.intersect1d(g.nb[x],g.nb[s])); lab[a,b]=lab[b,a]=s
        R=np.zeros((k,k))
        for a in N:
            for b in N:
                if b in (a,mate[a]): continue
                s=lab[a,b]; t=[int(z) for z in np.intersect1d(g.nb[s],g.nb[mate[a]]) if z!=a][0]
                o=[int(z) for z in np.intersect1d(g.nb[x],g.nb[t]) if z!=mate[a]]; R[pos[b],pos[o[0]]]+=1
        P=np.eye(k)-1/k; ev=np.linalg.eigvalsh(P@(R+R.T)/2@P); lows.append(ev[0]); traces.append(np.trace(R))
    print(f"G{n} row sum {k-2} least eigenvalue over vertices {min(lows):.2f} mean {np.mean(lows):.2f}; kernel would need mean form below {need:.2f}",flush=True)
