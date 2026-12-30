import argparse
import time

import numpy as np
import scipy.sparse as sp

import sister_graphs as sg


def edge_maps(g):
    e, N = g.edge, len(g.S)
    q = [t for x, y, u, w in g.S for t in (e(x, u), e(u, y), e(y, w), e(w, x))]
    side = sp.csr_matrix((np.ones(4*N), (np.repeat(np.arange(N), 4), q)), (N, len(g.E)))
    K = np.zeros((g.v+len(g.tri), len(g.E)))
    for (a, b), t in g.ei.items():
        K[a, t] = K[b, t] = 1
    for a, (x, y, z) in enumerate(g.tri):
        K[g.v+a, [e(x, y), e(y, z), e(x, z)]] = 1
    w, U = np.linalg.eigh(K.T@K)
    return side, side@U[:, w < 1e-8]


def dual_basis(g):
    N, out = len(g.S), []
    for real, f, U in g.blocks(1):
        X = sp.csr_matrix((f, (np.arange(N), g.o)), (N, len(g.reps)))@U
        out += [X] if real else [np.sqrt(2)*X.real, np.sqrt(2)*X.imag]
    T = np.hstack(out)
    w, U = np.linalg.eigh(T.T@T)
    keep = w > 1e-9*w[-1]
    return T@(U[:, keep]/np.sqrt(w[keep]))


def quiet(g):
    side, shifts = edge_maps(g)
    T = dual_basis(g)
    known = np.linalg.qr(np.hstack([shifts, np.ones((len(g.S), 1))]))[0]
    period = T@np.linalg.svd(known.T@T)[2][known.shape[1]:].T
    f = side.T@period
    r = sg.rk(f)
    print(f"G{g.n} p={period.shape[1]} rank of edge values {r} quiet periods {period.shape[1]-r}")


def symmetry(g):
    side, shifts = edge_maps(g)
    known = np.linalg.qr(np.hstack([shifts, np.ones((len(g.S), 1))]))[0]
    totals, trivial = [0, 0], [0, 0]
    for block in g.blocks(1):
        real, _, U = block
        d = U.shape[1]
        if d == 0:
            continue
        ranks = [np.linalg.matrix_rank(g.apply(m.T, [block])[:, :d], tol=1e-6) for m in (known, side)]
        for t, r in enumerate(ranks):
            totals[t] += (d-r)*(1 if real else 2)
            trivial[t] += (d-r)*(1 if real else 0)
    print(f"G{g.n} translations {len(g.H)}: periods {totals[0]}, fixed {trivial[0]}; quiet {totals[1]}, fixed {trivial[1]}")


def pieces(g):
    side, shifts = edge_maps(g)
    T = dual_basis(g)
    known = np.linalg.qr(np.hstack([shifts, np.ones((len(g.S), 1))]))[0]
    period = T@np.linalg.svd(known.T@T)[2][known.shape[1]:].T
    f = side.T@period
    w, U = np.linalg.eigh(f.T@f)
    q = period@U[:, w < 1e-8*w[-1]]
    A, s = g.A.astype(float), np.array(g.S)
    lam = sorted(set(np.round(np.linalg.eigvalsh(A)).astype(int)))[:2]
    out = []
    for t in lam:
        rows = []
        for c in q.T:
            X = np.zeros((g.v, g.v))
            for a, b in ((0, 1), (2, 3)):
                X[s[:, a], s[:, b]] = X[s[:, b], s[:, a]] = c
            rows.append((A@X-t*X).ravel())
        R = np.array(rows)
        out.append(len(R)-np.linalg.matrix_rank(R@R.T, tol=1e-8))
    print(f"G{g.n} quiet {q.shape[1]}, on one eigenspace only: {dict(zip(map(int, lam), map(int, out)))}")


def columns(g):
    side, shifts = edge_maps(g)
    T = dual_basis(g)
    known = np.linalg.qr(np.hstack([shifts, np.ones((len(g.S), 1))]))[0]
    P = T@np.linalg.svd(known.T@T)[2][known.shape[1]:].T
    s = np.array(g.S)
    rows = [np.flatnonzero((s == x).any(1)) for x in range(g.v)]

    def left(S):
        i = np.unique(np.concatenate([rows[x] for x in S]))
        return int((np.linalg.eigvalsh(P[i].T@P[i]) < 1e-10).sum())

    one = [left([x]) for x in range(g.v)]
    S = [int(np.argmin(one))]
    seen = [one[S[0]]]
    rng = np.random.default_rng(0)
    while seen[-1]:
        c = [int(x) for x in rng.choice(g.v, 12, replace=False) if x not in S]
        S.append(min(c, key=lambda x: left(S+[x])))
        seen.append(left(S))
    print(f"G{g.n} p={P.shape[1]} unseen by one column {dict(zip(*map(np.ndarray.tolist, np.unique(one, return_counts=True))))} unseen after each chosen column {seen}")


def shapes(g):
    side, shifts = edge_maps(g)
    T = dual_basis(g)
    known = np.linalg.qr(np.hstack([shifts, np.ones((len(g.S), 1))]))[0]
    P = T@np.linalg.svd(known.T@T)[2][known.shape[1]:].T
    s, p, rng = np.array(g.S), P.shape[1], np.random.default_rng(5)
    rank = lambda M: int((np.linalg.eigvalsh(M.T@M) > 1e-10).sum())
    out = {f"{k} random squares": rank(P[rng.choice(len(s), k, replace=False)]) for k in (int(.8*p), p)}
    x, y, z = g.tri[0]
    for name, V in (("one column", [x]), ("an edge", [x, y]), ("a triangle", [x, y, z])):
        out[name] = rank(P[np.isin(s, V).any(1)])
    print(f"G{g.n} p={p} dimensions seen by {out}")


def forms(g):
    w, V = np.linalg.eigh(g.A.astype(float))
    B = V[:, np.abs(w-w[0]) < 1e-6]
    i, j = np.triu_indices(B.shape[1])
    scale = np.where(i == j, 1.0, np.sqrt(2))
    s = np.array(g.S)
    M = np.zeros((len(i),)*2)
    for c in range(0, len(s), 1500):
        a, b, u, z = (B[s[c:c+1500, k]] for k in range(4))
        t = a[:, :, None]*b[:, None, :]-u[:, :, None]*z[:, None, :]
        t = ((t+t.transpose(0, 2, 1))/2)[:, i, j]*scale
        M += t.T@t
    ev = np.linalg.eigvalsh(M)
    print(f"G{g.n} forms on the least eigenspace equal on squares {int((ev < 1e-8*ev[-1]).sum())} of {len(ev)}")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("graph", type=int, choices=range(1, 9))
    a.add_argument("test", choices=["quiet", "symmetry", "pieces", "columns", "shapes", "forms"])
    o = a.parse_args()
    t0 = time.time()
    {"quiet": quiet, "symmetry": symmetry, "pieces": pieces, "columns": columns, "shapes": shapes, "forms": forms}[o.test](sg.Graph(o.graph))
    print(f"  {time.time()-t0:.0f}s")
