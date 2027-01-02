import argparse
import itertools

import numpy as np
from flint import fmpz, nmod_mat

from edge_readings import representatives
from sister_graphs import Graph
from square_lifts import exponents
from square_residues import field_rank


def centered(x, prime):
    return x - prime * np.rint(x / prime)


def cuts(g):
    group = np.asarray(g.H)
    i, j = np.asarray(list(representatives(g, itertools.combinations(range(g.v), 2)))).T
    x, y = group[:, i], group[:, j]
    assert len(i) * len(group) == g.v * (g.v - 1) // 2
    alone = np.logical_xor(g.A[i], g.A[j]).astype(np.int8)
    index = np.arange(len(i))
    alone[index, i] = alone[index, j] = -1
    side = 2 * g.d - 4
    assert np.all((alone == 1).sum(axis=1) == side)
    return i, j, x, y, alone


def cut_rows(g, data, char, p, a, b):
    i, j, x, y, alone = data
    values = (alone[a:b, x] + alone[a:b, y]) == 1
    rows = (char.astype(float) @ values.astype(float))
    if not (char - 1).any():
        side = 2 * g.d - 4
        assert np.all(rows.sum(axis=1) == side * (g.v - 2 - side))
    idx = np.arange(b-a)
    rows[idx, a+idx] += 6 * g.A[i[a:b], j[a:b]]
    return centered(rows, p)


def cut_relation(g, data, char, p, value):
    n = len(data[0])
    dt = np.int16 if p < 65536 else np.int32
    m = np.empty((n, n), dtype=dt)
    for a in range(0, n, 64):
        m[a:a+64] = cut_rows(g, data, char, p, a, min(n,a+64))
    idx = np.arange(n)
    m[idx,idx] = centered(m[idx,idx].astype(float) - value, p)
    if not (char - 1).any():
        assert np.array_equal(m, m.T)
    if n < 1800:
        k, d = nmod_mat(m.tolist(), p).nullspace()
        w = np.array(k.tolist(), dtype=np.int64)[:,:d]
        assert not (m.astype(float) @ w.astype(float) % p).any()
    else:
        w = field_rank(m, p, 384, True).astype(np.int64)
        del m
        right = w.astype(float)
        for a in range(0, n, 128):
            rows = cut_rows(g, data, char, p, a, min(n, a+128))
            assert not ((rows @ right - value * right[a:a+128]) % p).any()
    return w


def audit(g, data, char, p, w, sign):
    i, j, x, y, _ = data
    edge = g.A[i,j] != 0
    f, h, k = np.array(g.tri).T
    total = w.shape[1]
    aa = g.A.astype(float)
    checks = []
    for a in range(0, total, 32):
        c = w[:,a:a+32]
        z = np.zeros((g.v,g.v,c.shape[1]), dtype=np.float64)
        z[x,y] = z[y,x] = (char[:,None,None] * c[None,:,:]) % p
        d = (aa @ z.reshape(g.v,-1)).reshape(z.shape)
        parts = [z.sum(0),d.diagonal(axis1=0,axis2=1).T,z[f,h]+z[h,k]+z[k,f]]
        for u,v in [(i[edge],j[edge]),(j[edge],i[edge])]:
            parts.append(2*d[u,v]+z[u,v])
        if sign == 1:
            parts.append(d[i,j]+d[j,i]+z[i,j])
        if sign == -1:
            parts.extend([d[i,j]-d[j,i],c[edge]])
        checks.append((np.vstack(parts) % p).astype(np.int32))
    if not any(z.any() for z in checks):
        return 0
    a = np.hstack(checks)
    return int(nmod_mat(a[a.any(axis=1)].tolist(),p).rank())


def positions(g):
    i,j,u,v = g.S[0]
    other = [next(k for k in g.nb[a] if g.A[b,k]) for a,b in [(i,u),(u,j),(j,v),(v,i)]]
    return np.array([i,u,j,v,*other])


def observe(g,data,char,w,points):
    _,_,x,y,_ = data
    a = np.zeros((len(points),g.v,w.shape[1]),dtype=np.int64)
    for k,i in enumerate(points):
        for u,v in [(x,y),(y,x)]:
            h,j = np.where(u==i)
            a[k,v[h,j]] = char[h,None]*w[j]
    return a


def report(g,p,points,blocks):
    a = np.dstack(blocks) % p
    start = [1,2,3,4,8]
    rows = [nmod_mat(a[:k].reshape(-1,a.shape[-1]).tolist(),p).rank()
            if a.size else 0 for k in start]
    print("square", *points, "column ranks", *rows, "kernel", *[a.shape[-1]-r for r in rows])


def analyze(num, p, columns):
    assert fmpz(p).is_prime() and p % 3 == 1 and p < 100000
    g = Graph(num)
    data = cuts(g)
    root = next(r for r in (pow(k,(p-1)//3,p) for k in range(2,p)) if r != 1)
    roots = np.array([1, root, root*root % p], dtype=np.int64)
    values = [2*g.d + 5, -2*g.d - 4]
    collide = (values[0]-values[1]) % p == 0
    total = np.zeros(1 if collide else 2, dtype=int)
    excess = np.zeros_like(total)
    readings = []
    points = positions(g)
    for exp in exponents(g.H):
        char = roots[exp]
        for j in range(len(total)):
            w = cut_relation(g, data, char, p, values[j])
            if columns and j == 0:
                readings.append(observe(g, data, char, w, points))
                if exp.any():
                    conjugate = roots[-exp % 3]
                    u = cut_relation(g,data,conjugate,p,values[j])
                    assert u.shape == w.shape
                    readings.append(observe(g,data,conjugate,u,points))
            extra = audit(g, data, char, p, w, 0 if collide else 1-2*j)
            excess[j] += (2 if exp.any() else 1) * extra
            total[j] += (2 if exp.any() else 1) * w.shape[1]
    if columns:
        report(g,p,points,readings)
    print(f"G{num}, prime {p}, {'combined' if collide else 'positive, negative'}", *total, "excess", *excess)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(9))
    parser.add_argument("--prime", type=int, default=65539)
    parser.add_argument("--columns", action="store_true")
    args = parser.parse_args()
    for graph in args.graphs:
        analyze(graph, args.prime, args.columns)
