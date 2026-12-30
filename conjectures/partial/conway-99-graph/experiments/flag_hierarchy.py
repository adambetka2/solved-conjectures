import sys
import time
import warnings
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
import cvxpy as cp
import numpy as np
import scipy.sparse as sp

warnings.filterwarnings("ignore")


def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sgn(x):
    a,b=x
    if a>=0 and b>=0: return 0 if a==b==0 else 1
    if a<=0 and b<=0: return -1
    s=a*a-2*b*b
    return (1 if a>0 else -1) if s>0 else (1 if b>0 else -1)
O,Z,T=(1,0),(0,0),(0,1)
B2=[[(2,0),(0,-1),(0,-1)],[(0,-1),(2,0),(-2,0)],[(0,-1),(-2,0),(2,0)]]
def refl(i,v):
    c=Z
    for j in range(3): c=add(c,mul(B2[i][j],v[j]))
    w=list(v); w[i]=add(w[i],(-c[0],-c[1])); return tuple(w)
E3=[(O,Z,Z),(Z,O,Z),(Z,Z,O)]
def act(word,v):
    for s in reversed(word): v=refl(s,v)
    return v
def neg(v):
    return any(sgn(x)<0 for x in v)
@lru_cache(None)
def norm(word):
    w=list(word); out=[]
    while w:
        inv=w[::-1]
        for s in range(3):
            if neg(act(inv,E3[s])):
                out.append(s); w=strip([s]+w); break
        else: break
    return tuple(out)
def strip(w):
    s=w[0]; v=E3[s]
    for i in range(1,len(w)):
        u=refl(w[i],v)
        if neg(u) and v==E3[w[i]]: return w[1:i]+w[i+1:]
        v=u
    raise ValueError
def strip_general(w,root,name):
    v=root
    for i in range(len(w)):
        u=refl(w[i],v)
        if v==E3[w[i]]: return w[:i]+w[i+1:]
        v=u
    raise ValueError
RM={'b':E3[1],'c':E3[2],'k':(T,Z,O)}
RD={'a':E3[0],'c':E3[2]}
def left_reduce(w,roots):
    w=list(w); h=[]
    while True:
        for n,r in roots.items():
            if neg(act(w[::-1],r)):
                w=strip_general(w,r,n); h.append(n); break
        else: return norm(tuple(w)),h
def right_reduce(w,roots):
    v,h=left_reduce(tuple(reversed(w)),roots)
    return norm(tuple(reversed(v))),h[::-1]
L={'b':1,'c':2,'a':0}
def word(h): return tuple(L[x] for x in h if x!='k')
class Alg:
    def __init__(s,d,srg=False): s.d=d; s.srg=srg; s.memo={}
    def reduce(s,segs,ops):
        key=(segs,ops)
        if key in s.memo: return s.memo[key]
        g=[norm(x) for x in segs]; o=list(ops); res=None
        changed=True
        while changed and res is None:
            changed=False
            for i in range(len(o)):
                if o[i]=='E':
                    r,h=left_reduce(g[i+1],RM)
                    if h: g[i+1]=r; g[i]=norm(g[i]+word(h)); changed=True
                    r,h=right_reduce(g[i],RM)
                    if h:
                        v=norm(r+norm(word(h)))
                        if v!=g[i]: g[i]=v; changed=True
                        if i>0 and r==(0,) and o[i-1]=='E':
                            res=defaultdict(Q); e=Q(1,s.d-2); m=norm(word(h))
                            s.star_relation(res,g,o,i-1,m,e); break
                        if i>0 and r==() and o[i-1]=='P':
                            g=g[:i]+[norm(m2+g[i+1]) for m2 in [norm(word(h))]]+g[i+2:]; o=o[:i]+o[i+1:]; changed=True; break
                else:
                    r,h=left_reduce(g[i+1],RD)
                    if h: g[i+1]=r; changed=True
                    r,h=right_reduce(g[i],RD)
                    if h: g[i]=r; changed=True
            if res is not None or changed: continue
            for i in range(len(o)-1):
                if g[i+1]==():
                    k='P' if 'P' in (o[i],o[i+1]) else 'E'
                    g=g[:i+1]+g[i+2:]; o=o[:i]+[k]+o[i+2:]; changed=True; break
                if g[i+1]==(0,) and o[i]==o[i+1]=='E':
                    res=defaultdict(Q); s.star_relation(res,g,o,i,(),Q(1,s.d-2)); break
        if res is None and s.srg:
            for i in range(len(o)-2):
                if o[i]==o[i+1]==o[i+2]=='P' and g[i+1]==g[i+2]==(1,):
                    res=defaultdict(Q)
                    for c,gg,oo in ((Q(s.d-2,s.d**2),g[:i+1]+g[i+3:],o[:i]+['P']+o[i+3:]),(-Q(1,s.d),g[:i+2]+g[i+3:],o[:i+2]+o[i+3:])):
                        for k,v in s.reduce(tuple(gg),tuple(oo)).items(): res[k]+=c*v
                    break
        if res is None: res={(tuple(g),tuple(o)):Q(1)}
        res={k:v for k,v in res.items() if v}
        s.memo[key]=res
        return res
    def star_relation(s,res,g,o,i,m,e):
        for c,mid,op in ((e*s.d,(),'P'),(-e,(),'E'),(-e,(2,),'E')):
            gg=g[:i]+[norm(g[i]+mid)]+[norm(m+g[i+2])]+g[i+3:]
            for k,v in s.reduce(tuple(gg),tuple(o[:i]+[op]+o[i+2:])).items(): res[k]+=c*v
    def times(s,x,y):
        out=defaultdict(Q)
        for (g,o),c in x.items():
            for (h,p),e in y.items():
                seg=g[:-1]+(norm(g[-1]+h[0]),)+h[1:]
                for k,v in s.reduce(seg,o+p).items(): out[k]+=c*e*v
        return {k:v for k,v in out.items() if v}
def star(x): return {(tuple(tuple(reversed(q)) for q in reversed(g)),tuple(reversed(o))):c for (g,o),c in x.items()}


SRG=False
AVERAGES=True
GEN={'a':((( (0,),),()),),'b':((((1,),),()),),'c':((((2,),),()),),'E':((((),()),('E',)),),'P':((((),()),('P',)),)}
GEN={k:{v[0]:Q(1)} for k,v in GEN.items()}
def plus(*t):
    o=defaultdict(Q)
    for c,x in t:
        for k,v in x.items(): o[k]+=c*v
    return {k:v for k,v in o.items() if v}
def clean(x): return {k:v for k,v in x.items() if (k[1][-1]!='P' or k[0][-1]!=()) and (AVERAGES or 'P' not in k[1])}
def build(d,L,kernel,gens='abcE',relgens='abcEP',maxsym=4000):
    A=Alg(d,SRG); w=GEN['E']; T=lambda s,x: clean(A.times(GEN[s],x))
    S={next(iter(w))}; fr=[w]; seen={frozenset(w.items())}
    for _ in range(L):
        nf=[]
        for x in fr:
            for s in gens:
                y=T(s,x); f=frozenset(y.items())
                if f in seen or not y: continue
                seen.add(f); nf.append(y); S|=set(y)
        fr=nf
    a,b,c=(lambda x:T('a',x)),(lambda x:T('b',x)),(lambda x:T('c',x))
    rel=[plus((1,b(w)),(-1,w)),plus((1,w),(1,c(w)),(1,b(c(w))))]
    if kernel: rel.append(plus((1,w),(1,a(w)),(1,b(a(w))),(1,a(b(a(w))))))
    R=[];seen=set();fr=[r for r in rel if r]
    for _ in range(L+2):
        nf=[]
        for r in fr:
            f=frozenset(r.items())
            if f in seen: continue
            seen.add(f)
            if set(r)<=S: R.append(r)
            elif len(set(r)-S)>3: continue
            for s in relgens:
                y=T(s,r)
                if y: nf.append(y)
        fr=nf
        if len(seen)>60000: break
    S=sorted(S,key=lambda k:(sum(map(len,k[0]))+len(k[1]),k)); at={k:i for i,k in enumerate(S)}
    M=np.zeros((len(R),len(S)))
    for i,r in enumerate(R):
        for k,v in r.items(): M[i,at[k]]=float(v)
    return A,S,M
def quotient(M,n):
    piv=[];M=M.copy();r=0
    for c in range(n-1,-1,-1):
        if r==len(M): break
        p=r+np.argmax(abs(M[r:,c])); 
        if abs(M[p,c])<1e-9: continue
        M[[r,p]]=M[[p,r]]; M[r]/=M[r,c]; q=np.flatnonzero(abs(M[:,c])>1e-13); q=q[q!=r]; M[q]-=np.outer(M[q,c],M[r]); piv.append(c); r+=1
    free=[c for c in range(n) if c not in set(piv)]
    X=np.zeros((n,len(free)))
    for j,c in enumerate(free): X[c,j]=1
    for i,c in enumerate(piv): X[c]=-M[i,free]
    return free,X
def scalars(A,S):
    ids={};rows=[]
    n=len(S); G=[[None]*n for _ in range(n)]
    st=[star({k:Q(1)}) for k in S]
    for i in range(n):
        for j in range(i,n):
            y=A.times(st[i],{S[j]:Q(1)}); t={}
            for k,v in y.items():
                if k[1]and(k[1][-1]=='P' and k[0][-1]==() or k[1][0]=='P' and k[0][0]==()): continue
                if not AVERAGES and 'P' in k[1]: continue
                q=next(iter(star({k:Q(1)}))); k=min(k,q); t[k]=t.get(k,0)+float(v)
            for k in t: ids.setdefault(k,len(ids))
            G[i][j]=t; G[j][i]=t
    return ids,G
def solve(d,L,kernel,verbose=True,gens='abcE'):
    t0=time.time(); A,S,M=build(d,L,kernel,gens); n=len(S); free,X=quotient(M,n); ids,G=scalars(A,S)
    I,J,V=[],[],[]
    for i in range(n):
        for j in range(n):
            for k,v in G[i][j].items(): I.append(i*n+j);J.append(ids[k]);V.append(v)
    C=sp.csr_matrix((V,(I,J)),(n*n,len(ids)))
    f=len(free); one=S.index(next(iter(GEN['E']))) 
    Fsel=sp.csr_matrix((np.ones(f),(range(f),free)),(f,n))
    full=sp.kron(sp.eye(n),sp.eye(n)).tocsr()
    XX=sp.csr_matrix(X); eq=[]
    D=sp.eye(n).tocsr()-XX@Fsel
    D=D[np.unique(D.nonzero()[0])] if D.nnz else D[:0]
    K=(sp.kron(D,sp.eye(n))@C).tocsr() if D.shape[0] else sp.csr_matrix((0,len(ids)))
    K=K[np.unique(K.nonzero()[0])]
    if verbose: print(f"d={d} L={L} symbols {n} basis {f} scalars {len(ids)} equations {K.shape} {time.time()-t0:.0f}s",flush=True)
    if K.shape[0]:
        kk=(K.T@K).toarray(); w,U=np.linalg.eigh(kk); N=U[:,w<1e-9*max(1,w[-1])]
    else: N=np.eye(len(ids))
    H=(sp.kron(Fsel,Fsel)@C)@N; 
    z=cp.Variable(N.shape[1]); Gm=cp.reshape(H@z,(f,f),order='C')
    ow=next(iter(GEN['E'])); e=C[one*n+one]@N
    a=lambda x:A.times(GEN['a'],x); v=a(GEN['E']); v={k:c for k,c in v.items()}; bv=A.times(GEN['b'],v)
    obj=np.zeros(len(ids)); y=A.times(star(v),bv)
    for k,c in y.items(): obj[ids[min(k,next(iter(star({k:Q(1)}))))]]+=float(c)
    if verbose: print("  free parameters",N.shape[1],f"{time.time()-t0:.0f}s",flush=True)
    if kernel:
        t=cp.Variable(); P=cp.Problem(cp.Maximize(t),[Gm-t*np.eye(f)>>0,e@z==1,t<=1])
    else: P=cp.Problem(cp.Minimize((obj@N)@z),[Gm>>0,e@z==1])
    P.solve(solver=cp.CLARABEL); 
    print(f"d={d} L={L} {'margin' if kernel else 'least'} {P.value} {P.status} {time.time()-t0:.0f}s",flush=True)
    return P.value


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for d in (4, 6, 8, 14):
        for length in range(2, top + 1):
            solve(d, length, False, False)
        for length in range(3, top + 1):
            solve(d, length, True, False)
    AVERAGES = False
    print("vertex averages set to zero", flush=True)
    for d in (4, 6, 8, 14):
        for length in range(3, top + 1):
            solve(d, length, True, False)
