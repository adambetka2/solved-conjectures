import argparse

import numpy as np
from flint import fmpz

from period_pencil import nullspace
from sister_graphs import Graph
from square_lifts import exponents
from square_residues import field_rank


def reduce(a, p):
    return (a - p * np.rint(a / p)).astype(np.int32)


def kernel(a, p):
    if not min(a.shape):
        return np.eye(a.shape[1], dtype=np.int32)
    if a.shape[1] < 700:
        return reduce(nullspace(a.astype(np.int64), p), p)
    b = field_rank(a.copy(), p, 320, True)
    if b.size:
        for i in range(0, len(a), 128):
            assert not reduce(a[i:i+128].astype(float) @ b.astype(float), p).any()
    return b


def mode_data(g, p):
    exp = [s for q in exponents(g.H) for s in ([q, -q % 3] if q.any() else [q])]
    ids = {x.tobytes(): i for i, x in enumerate(exp)}
    root = next(k for k in (pow(i, (p-1)//3, p) for i in range(2, p)) if k != 1)
    values = np.array([1, root, root*root % p])
    h = np.array(g.H)
    seen = set()
    points = []
    for i in range(g.v):
        if i not in seen:
            seen.update(h[:, i])
            points.append(i)
    assert len(h)*len(points) == g.v
    E, F, a, b = [], [], [], []
    for i, q in enumerate(exp):
        B = np.zeros((g.v, len(points)), dtype=np.int64)
        B[h[:, points], np.arange(len(points))] = values[q, None]
        Y = g.A @ B
        for r, group, labels in [(4,E,a),(-5,F,b)]:
            W = B @ nullspace((Y-r*B)[points], p) % p
            assert not ((g.A @ W-r*W) % p).any()
            group.append(W)
            labels.extend([i]*W.shape[1])
    E, F = np.hstack(E), np.hstack(F)
    assert E.shape == (243,132) and F.shape == (243,110)
    table = np.array([[ids[((x+y) % 3).tobytes()] for y in exp] for x in exp])
    return E, F, np.array(a), np.array(b), table, points


def bases(g, p):
    E, F, a, b, table, _ = mode_data(g, p)
    return E, F, table[np.ix_(b,a)]


def neighborhood(g, p, root):
    E, F, table = bases(g, p)
    n = np.array([w for tri in g.tri if root in tri for w in tri if w != root])
    assert sorted(n.tolist()) == sorted(g.nb[root].tolist())
    i,j,u,v = np.array(g.S)[g.reps].T
    blocks = []
    for c in np.unique(table):
        f,e = np.where(table == c)
        def term(x,y):
            return F[np.ix_(x,f)] * E[np.ix_(y,e)]
        square = reduce(term(i,j)+term(j,i)+term(u,v)+term(v,u), p)
        w = kernel(square,p)
        if w.size:
            assert not reduce(square.astype(float) @ w.astype(float), p).any()
            blocks.append((f,e,w))
    d = sum(w.shape[1] for _,_,w in blocks)
    left = np.zeros((len(n), F.shape[1], d), dtype=np.int32)
    right = np.zeros((len(n), E.shape[1], d), dtype=np.int32)
    a = 0
    for f,e,w in blocks:
        b = a+w.shape[1]
        q = w.astype(float)
        for t in np.unique(f):
            s = f == t
            left[:,t,a:b] = reduce(E[np.ix_(n,e[s])] @ q[s],p)
        for t in np.unique(e):
            s = e == t
            right[:,t,a:b] = reduce(F[np.ix_(n,f[s])] @ q[s],p)
        a = b
    return n,left,right


def profile(n, a, b, p):
    d = a.shape[-1]
    h = kernel(a.reshape(-1,d),p)
    r = [h.shape[1]]
    for i in range(0,len(n),2):
        if h.shape[1]:
            z = reduce(b[i:i+2].reshape(-1,d).astype(float) @ h.astype(float),p)
            k = kernel(z,p)
            h = reduce(h.astype(float) @ k.astype(float),p)
        r.append(h.shape[1])
    return r


def run(num, p, root):
    assert fmpz(p).is_prime() and 1000 < p < 70000 and p % 3 == 1
    g = Graph(num)
    n,a,b = neighborhood(g,p,root)
    print("G",num,"prime",p,"root",root,"extended",a.shape[-1],flush=True)
    for r,l,t in [(4,a,b),(-5,b,a)]:
        print("G",num,"mode",r,"kernels",*profile(n,l,t,p),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+")
    parser.add_argument("--prime", type=int, default=65539)
    parser.add_argument("--root", type=int, default=0)
    args = parser.parse_args()
    for graph in args.graphs:
        run(graph,args.prime,args.root)
