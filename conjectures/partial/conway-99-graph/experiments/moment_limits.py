import argparse

import numpy as np

from sister_graphs import Graph, characters


def bound(points, weights, moments):
    power = moments//2
    if moments % 2:
        weights = weights*points
    basis = np.polynomial.legendre.legvander(2*points-1, power)
    gram = (basis*weights[:, None]).T@basis
    ones = np.ones(power+1)
    return 1/(ones@np.linalg.solve(gram, ones))


def model(side, other, ambient, moments):
    a, b = side/ambient, other/ambient
    low, high = ((np.sqrt(a*(1-b))-s*np.sqrt(b*(1-a)))**2 for s in (1, -1))
    t = (np.arange(200001)+.5)/200001*np.pi
    x = (low+high)/2+(high-low)/2*np.cos(t)
    density = np.sqrt(np.maximum((high-x)*(x-low), 0))/(2*np.pi*a*x*(1-x))
    w = density*(high-low)/2*np.sin(t)*np.pi/len(t)
    x, w = np.r_[x, 0], np.r_[w, max(1-w.sum(), 0)]
    return [bound(x, w, k)*side for k in moments]


def parameters(v, k, r, s):
    f = (k+(v-1)*s)//(s-r)
    e = v-1-f
    edges = v*k//2
    return {"squares": v*(v-1-k)//4, "thin": edges*2//3-v+1, "pairs": v*(v-1)//2,
            "local": edges+v, "commuting": f*(f+1)//2+e*(e+1)//2, "rest": v*(v-1-k)//2}


def forecast(p, exact, moments):
    ambient, other = (p["rest"], p["commuting"]-p["local"]) if exact else (p["pairs"], p["commuting"])
    return np.array(model(p["squares"]-p["thin"], other-p["thin"], ambient-p["thin"], moments))


def angles(g):
    v, k = g.v, g.d
    r, s = 4, -5
    a, one, j = g.A.astype(float), np.eye(v), np.ones((v, v))
    parts = (((a-s*one)-(k-s)/v*j)/(r-s), ((a-r*one)-(k-r)/v*j)/(s-r))
    x, y = np.nonzero(np.triu(1-a-one))
    m = len(x)
    index = np.full((v, v), -1)
    index[x, y] = index[y, x] = np.arange(m)
    q = np.array(g.S)
    swap = np.empty(m, dtype=int)
    left, right = index[q[:, 0], q[:, 1]], index[q[:, 2], q[:, 3]]
    swap[left], swap[right] = right, left
    size = len(g.H)
    orbit, shift, reps = np.full(m, -1), np.zeros(m, dtype=int), []
    for i in range(m):
        if orbit[i] < 0:
            for n, h in enumerate(g.H):
                z = index[h[x[i]], h[y[i]]]
                orbit[z], shift[z] = len(reps), n
            reps.append(i)
    reps = np.array(reps)
    assert len(reps)*size == m
    kernel = sum(p[x[reps]][:, x]*p[y[reps]][:, y]+p[x[reps]][:, y]*p[y[reps]][:, x] for p in parts)
    turn = np.zeros((len(reps), m))
    turn[np.arange(len(reps)), swap[reps]] = 1
    order, starts = np.argsort(orbit, kind="stable"), np.arange(0, m, size)
    plain, exact = [], []
    for ch in characters(g.H):
        c = ch[shift]
        fold = lambda z: np.add.reduceat((z*c)[:, order], starts, axis=1)
        w, u = np.linalg.eigh(fold(kernel))
        values, z = np.linalg.eigh(fold(turn))
        even, zero = z[:, values > .5], u[:, w > 1-1e-7]
        plain.append(np.linalg.eigvalsh(even.conj().T@((u*w)@(u.conj().T@even))))
        cross = zero.conj().T@even
        exact.append(np.linalg.eigvalsh(cross.conj().T@cross))
    return [np.clip(np.concatenate(z), 0, 1) for z in (plain, exact)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="*", choices=range(1, 9))
    parser.add_argument("--moments", type=int, default=6)
    args = parser.parse_args()
    ks = range(2, args.moments+1)
    old, new = parameters(243, 22, 4, -5), parameters(99, 14, 3, -4)
    base = {}
    for exact in (False, True):
        base[exact] = forecast(old, exact, ks)
        print("model", "edges exact" if exact else "plain", "moments", list(ks),
              "243:", np.round(base[exact]/old["squares"], 4), "99:", np.round(forecast(new, exact, ks), 1), flush=True)
    for n in args.graphs:
        g = Graph(n)
        for exact, x in zip((False, True), angles(g)):
            assert len(x) == old["squares"]
            p = int((x > 1-1e-7).sum())-old["thin"]
            b = np.array([bound(x, np.ones(len(x)), k)-old["thin"] for k in ks])
            scaled = forecast(new, exact, ks)*b/base[exact]
            print(f"G{n}", "edges exact" if exact else "plain", "periods", p, "ratios", np.round(b/old["squares"], 4),
                  "scaled m at 99", np.round(298+scaled).astype(int), flush=True)
