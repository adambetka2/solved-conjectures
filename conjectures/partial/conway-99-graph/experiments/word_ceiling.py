import itertools
import warnings
import numpy as np, cvxpy as cp
from collections import defaultdict

warnings.filterwarnings('ignore')
n=693
def reduce(w):
    for i in range(len(w)-1):
        if w[i]=='t' and w[i+1]=='t':
            r=defaultdict(float)
            for a,c in reduce(w[:i]+w[i+2:]).items(): r[a]+=2*c
            for a,c in reduce(w[:i]+('t',)+w[i+2:]).items(): r[a]+=c
            return r
    return {w:1.0}
def canon(w):
    if len(w)>1 and w[0]=='t' and w[-1]=='t':
        r=defaultdict(float)
        for a,c in reduce(w[1:-1]).items():
            for b,d in canon(a).items(): r[b]+=2*c*d
        for a,c in reduce(w[1:]).items():
            for b,d in canon(a).items(): r[b]+=c*d
        return r
    best=min(min(w[i:]+w[:i],(w[i:]+w[:i])[::-1]) for i in range(max(1,len(w))))
    return {best:1.0}
def tr(poly):
    r=defaultdict(float)
    for w,c in poly.items():
        for a,d in canon(w).items(): r[a]+=c*d
    return r
def pmul(p,q):
    r=defaultdict(float)
    for a,c in p.items():
        for b,d in q.items():
            for e,f in reduce(a+b).items(): r[e]+=c*d*f
    return r
def deg(w): return sum(x=='h' for x in w)
def basis(d):
    out=[]
    for k in range(d+1):
        for mask in itertools.product([0,1],repeat=k+1):
            w=()
            for i in range(k):
                if mask[i]: w+=('t',)
                w+=('h',)
            if mask[k]: w+=('t',)
            out.append(w)
    return out
def rev(w): return w[::-1]
def chi(w): return (-11.0)**deg(w)*(-1.0)**(len(w)-deg(w))
var={}
def V(w):
    if w not in var: var[w]=cp.Variable(name=''.join(w) or '1')
    return var[w]
def expr(poly): 
    t=tr(poly); return sum(c*n*12.0**deg(w)*V(w) for w,c in t.items() if abs(c)>1e-12)
def chival(poly): return sum(c*chi(w) for w,c in poly.items())
def solve(d,locdeg,extra=None,verbose=False):
    var.clear()
    kk=cp.Variable(nonneg=True); k=kk*n
    B=basis(d); cons=[]
    def mom(B,mid):
        N=len(B)
        rows=[]
        for u in B:
            row=[]
            for v in B:
                p=pmul(pmul({rev(u):1.0},mid),{v:1.0})
                row.append(expr(p)-k*chival(p))
            rows.append(row)
        M=cp.bmat([[cp.reshape(x,(1,1),order='C') if hasattr(x,'shape') else x for x in r] for r in rows])
        S=cp.Variable((N,N),PSD=True)
        sc=np.array([12.0**-deg(u) for u in B])
        return [cp.multiply(np.outer(sc,sc),M)/n==S]
    cons+=mom(B,{():1.0})
    L=basis(locdeg)
    cons+=mom(L,{():12.0,('h',):-1.0})
    cons+=mom(L,{():12.0,('h',):1.0})
    h,t=('h',),('t',)
    def fix(w,val):
        c=canon(w); assert len(c)==1; return [V(next(iter(c)))==val/(n*12.0**deg(w))]
    cons+=fix((),n)+fix(t,0)+fix(h,0)+fix(('t','h'),0)+fix(('h','h'),12*n)+fix(('h','h','t'),0)
    W=lambda w: V(next(iter(canon(w))))*n*12.0**deg(w)
    mu=W(h*3); th=W(h*3+t)
    cons+=[W(h+t+h+t)/n==2*mu/n]
    K=[{():1.0},{h:1.0},{h*2:1.0,():-12.0}]
    for m in range(3,2*d+2):
        r=pmul({h:1.0},K[m-1])
        for w,c in K[m-2].items(): r[w]-= (11 if m>2 else 12)*c
        K.append(r)
    maxd=max(2*d,2*locdeg+1)
    def comps(total,parts):
        if parts==1: yield (total,); return
        for a in range(1,total): 
            for r in comps(total-a,parts-1): yield (a,)+r
    for D in range(1,maxd+1):
        cons+=[expr(K[D])/n/12.0**D>=0]
        for parts in range(1,D+1):
            for c in comps(D,parts):
                p={():1.0}
                for a in c: p=pmul(pmul(p,K[a]),{t:1.0})
                cons+=[expr(p)/n/12.0**D>=0]
    cons+=[W(h*4)/n/12**4<=(576+5*mu/n+th/n)/12**4, mu/n+th/n<=12]
    if maxd>=5: cons+=[W(h*5)/n/12**5>=35*mu/n/12**5]
    if extra: cons+=extra(W,canon,expr,K,pmul,h,t,mu,th)
    pr=cp.Problem(cp.Maximize(kk),cons)
    pr.solve(solver=cp.CLARABEL,verbose=verbose)
    return pr.status,k.value
def walk_cap(c):
    return lambda W,canon,expr,K,pmul,h,t,mu,th: [expr(pmul(K[3],K[3]))/n/12**6<=c/12**6]


def fourth_cap(c):
    return lambda W,canon,expr,K,pmul,h,t,mu,th: [W(h*4)/n/12**4<=c/12**4]


def joint_cap(c,m,t0,prisms,bent):
    def extra(W,canon,expr,K,pmul,h,t,mu,th):
        return [W(h*4)/n/12**4<=(c+m*mu/n+t0*th/n)/12**4,mu/n<=6*prisms/n,th/n<=bent]
    return extra


if __name__=='__main__':
    for d,l in [(1,1),(2,2),(3,2),(3,3)]:
        print("degrees",d,l,solve(d,l),flush=True)
    for c in [69696,34848,17424,8712]:
        print("three-step cap",c,solve(3,2,walk_cap(c)),flush=True)
    for c in [500,420,340]:
        print("fourth moment cap",c,solve(3,2,fourth_cap(c)),flush=True)
    print("cube count with 849 prisms",solve(3,2,joint_cap(552,7,2,849,24)),flush=True)
    print("cube count without prisms and bent returns",solve(3,2,joint_cap(552,7,2,0,0)),flush=True)
