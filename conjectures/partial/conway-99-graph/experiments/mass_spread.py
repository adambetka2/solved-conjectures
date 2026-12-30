import argparse

import numpy as np
import scipy.linalg as sl
import scipy.sparse as sp

import sister_graphs as sg


def entries(g):
    s = np.array(g.S)
    index, sign = -np.ones((g.v, g.v), int), np.zeros((g.v, g.v))
    for a, b, e in ((0, 1, 1), (2, 3, -1)):
        index[s[:, a], s[:, b]] = index[s[:, b], s[:, a]] = np.arange(len(s))
        sign[s[:, a], s[:, b]] = sign[s[:, b], s[:, a]] = e
    return index, sign


def equations(g, index, sign, chosen):
    near = [np.flatnonzero(g.A[x]) for x in range(g.v)]
    done, row, col, val = set(), [], [], []
    for u in chosen:
        for w in range(g.v):
            if w == u or g.A[u, w] or (w, u) in done:
                continue
            p = np.concatenate([[u], near[u], np.full(len(near[w]), u)])
            q = np.concatenate([[w], np.full(len(near[u]), w), near[w]])
            i = index[p, q]
            keep = i >= 0
            row.append(np.full(keep.sum(), len(done)))
            col.append(i[keep])
            val.append(sign[p, q][keep])
            done.add((u, w))
    data = np.concatenate(val), (np.concatenate(row), np.concatenate(col))
    return sp.csr_matrix(data, (len(done), len(g.S)))


def share(E, T):
    G, B = (E@E.T).toarray(), E[:, T].toarray()
    G[np.diag_indices(len(G))] += 1e-7
    return 1-np.sum(B*sl.cho_solve(sl.cho_factor(G), B))/len(T)


def rounds(E, T, depth):
    V = [E[:, T].toarray()]
    for _ in range(depth):
        V.append(E@(E.T@V[-1]))
    m = [np.sum(V[j//2]*V[j-j//2])/len(T) for j in range(2*depth)]
    out = []
    for d in range(1, depth+1):
        h = np.array(m[:d])
        H = np.array([[m[i+j+1] for j in range(d)] for i in range(d)])
        s = 1/np.sqrt(np.diag(H))
        out.append(1-(h*s)@np.linalg.lstsq(H*np.outer(s, s), h*s, rcond=1e-13)[0])
    return out


def projected(g, x):
    w, V = np.linalg.eigh(g.A.astype(float))
    lam = np.round(w).astype(int)
    low, middle = sorted(set(lam))[:2]
    F, E = (V[:, lam == t]@V[:, lam == t].T for t in (low, middle))
    ball = {x} | set(map(int, np.flatnonzero(g.A[x])))
    rules = [((i, j),) for i in range(g.v) for j in range(i, g.v)
             if (i == j or g.A[i, j]) and (i in ball or j in ball)]
    rules += [((p, q), (u, w)) for p, q, u, w in g.S if ball & {p, q, u, w}]
    seen = [((x, y),) for y in range(g.v) if y != x and not g.A[x, y]]

    def pairing(C, D):
        a, i, j = map(np.array, zip(*[(t, *e) for t, c in enumerate(C) for e in c]))
        b, k, l = map(np.array, zip(*[(t, *e) for t, c in enumerate(D) for e in c]))
        M = sum(P[np.ix_(i, r)]*Q[np.ix_(j, s)] for P, Q in ((E, F), (F, E)) for r, s in ((k, l), (l, k)))/2
        left = sp.csr_matrix((np.ones(len(a)), (a, np.arange(len(a)))), (len(C), len(a)))
        right = sp.csr_matrix((np.ones(len(b)), (b, np.arange(len(b)))), (len(D), len(b)))
        return left@(right@M.T).T

    G, H = pairing(rules, rules), pairing(rules, seen)
    w, V = np.linalg.eigh(G)
    keep = w > 1e-9
    Z = (V[:, keep].T@H)/np.sqrt(w[keep])[:, None]
    return 4*(np.diag(pairing(seen, seen))-(Z**2).sum(0)).mean()


def region(g, name, rng):
    x, a, b = map(int, g.tri[int(rng.integers(len(g.tri)))])
    near = lambda u: list(map(int, np.flatnonzero(g.A[u])))
    chosen = {"vertex": [x], "neighborhood": [x]+near(x), "edge": [x]+near(x)+near(a),
              "triangle": near(x)+near(a)+near(b), "all": list(range(g.v))}[name]
    s = np.array(g.S)
    if name in ("vertex", "neighborhood"):
        return chosen, np.flatnonzero((s == x).any(1))
    pairs = ((x, a),) if name == "edge" else ((x, a), (a, b), (x, b))
    return list(dict.fromkeys(chosen)), np.flatnonzero(
        np.any([(s == p).any(1) & (s == q).any(1) for p, q in pairs], axis=0))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("graph", type=int)
    p.add_argument("region", choices=["vertex", "neighborhood", "edge", "triangle", "all", "projected"])
    p.add_argument("--rounds", type=int)
    o = p.parse_args()
    g = sg.Graph(o.graph)
    if o.region == "projected":
        t = projected(g, int(np.random.default_rng(0).integers(g.v)))
        raise SystemExit(f"G{g.n} projected: share {t:.4f}, bound {t*len(g.S):.0f}")
    chosen, T = region(g, o.region, np.random.default_rng(0))
    E = equations(g, *entries(g), chosen)
    if o.rounds:
        print(f"G{g.n} {o.region} shares by round", " ".join(f"{t:.3f}" for t in rounds(E, T, o.rounds)))
    else:
        t = share(E, T)
        print(f"G{g.n} {o.region}: {len(chosen)} rows, {len(T)} squares, share {t:.4f}, bound {t*len(g.S):.0f}")
