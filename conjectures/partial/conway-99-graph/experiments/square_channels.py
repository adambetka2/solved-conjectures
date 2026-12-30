import argparse

import numpy as np
from scipy import sparse, linalg
from scipy.linalg import toeplitz

from square_lifts import exponents

from sister_graphs import Graph


def reflector(g, constant):
    m = np.sqrt(g.d-1.75)
    return (g.A+0.5*np.eye(g.v))/m+(constant-(g.d+0.5)/m)/g.v


def opposite(g):
    a, b = np.nonzero(g.A)
    ids = np.full(g.A.shape, -1, dtype=int)
    ids[a, b] = np.arange(len(a))
    i = []
    j = []
    for x, y, u, v in g.S:
        i.extend([ids[x,u], ids[u,x], ids[x,v], ids[v,x]])
        j.extend([ids[y,v], ids[v,y], ids[y,u], ids[u,y]])
    h = sparse.csr_matrix((np.ones(len(i)), (i,j)), shape=(len(a),len(a)))
    h = h+h.T
    assert np.all(h@np.ones(len(a)) == g.d-2)
    return a, b, h


def opposite_labels(g):
    x = np.zeros(g.A.shape, dtype=int)
    y = np.zeros(g.A.shape, dtype=int)
    for a,b,u,v in g.S:
        x[a,b] = x[b,a] = u
        y[a,b] = y[b,a] = v
        x[u,v] = x[v,u] = a
        y[u,v] = y[v,u] = b
    return x, y, (g.A+np.eye(g.v))==0


def block(j, l, r, labels):
    x, y, far = labels
    u, v = x[j,:,None], y[j,:,None]
    p, q = x[l,None,:], y[l,None,:]
    return (r[u,p]*r[v,q]+r[u,q]*r[v,p])*far[j,:,None]*far[l,None,:]*0.5


def measure(j, l, r, labels, darts):
    a, b, h = darts
    z = block(j, l, r, labels)
    w = (r@z@r)[a,b]
    t = h@(r[a,j]*r[b,l])*0.5
    return np.array([np.vdot(z,z), w@w, w@t, t@t])


def test(n, constant, fixed):
    g = Graph(n)
    r = reflector(g, constant)
    labels = opposite_labels(g)
    darts = opposite(g)
    assert np.allclose(r@r, np.eye(g.v)+(constant**2-1)/g.v)
    if fixed:
        pairs = [(0,0), g.E[0], g.S[0][:2]]
        for j,l in pairs:
            s = measure(j, l, r, labels, darts)
            print(f'G{n}', j,l, s.round(6), f'ratios {s[1]/s[0]:.5f} {s[2]/s[0]:.5f}')
        return
    totals = np.zeros((3,4))
    done = set()
    for j in range(g.v):
        for l in range(j,g.v):
            if (j,l) in done:
                continue
            orbit = {g.move(h,(j,l)) for h in g.H}
            done.update(orbit)
            totals[0 if j==l else 1 if g.A[j,l] else 2] += len(orbit)*(1 if j==l else 2)*measure(j,l,r,labels,darts)
    assert len(done)==g.v*(g.v+1)//2
    s = totals.sum(axis=0)
    if abs(constant)==1:
        assert np.isclose(s[3], 2*len(g.S))
    print(f'G{n}', constant, totals.round(3), s.round(3), f'ratios {s[1]/s[0]:.5f} {s[2]/s[0]:.5f}')


def spectrum(g, constant):
    r = reflector(g, constant)
    p = np.array(g.S)[g.reps].reshape(-1,2)
    a, b = p.T
    i, j = np.array(g.H)[:,p].transpose(2,0,1)
    w = np.exp(2j*np.pi/3)
    for c in exponents(g.H):
        d = np.zeros((len(a),len(a)), dtype=complex)
        for t, z in enumerate(w**c):
            d += z*(r[a[:,None],i[t]]*r[b[:,None],j[t]]+r[a[:,None],j[t]]*r[b[:,None],i[t]])
        assert np.allclose(d,d.T.conj())
        points = linalg.eigvals(d[np.arange(len(a))^1],overwrite_a=True,check_finite=False)
        yield points
        if c.any():
            yield points.conj()


def moments(n, constant, order):
    g = Graph(n)
    ev = np.concatenate(list(spectrum(g, constant)))
    assert np.max(abs(ev)) < 1+1e-7 and len(ev)==2*len(g.S)
    u = np.array([np.sum(ev**k).real for k in range(order+1)])
    print(f'G{n}', constant, np.sum(abs(ev-1)<1e-7), np.sum(abs(ev+1)<1e-7), u[:8].round(5))
    for k in (3,4,5,6,8,12,16,24,32,64,128,256,512):
        if k>order+1:
            break
        t = toeplitz(u[:k])
        a = linalg.solve(t, np.ones(k), assume_a='pos')
        print(k, round(t.mean(),3), round(1/a.sum(),3))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--fixed', action='store_true')
    parser.add_argument('--moments', type=int, default=0)
    parser.add_argument('--constant', type=int, default=1, choices=(-1,0,1))
    parser.add_argument('graphs', type=int, nargs='+')
    options = parser.parse_args()
    for graph in options.graphs:
        if options.moments:
            moments(graph, options.constant, options.moments)
        else:
            test(graph, options.constant, options.fixed)
