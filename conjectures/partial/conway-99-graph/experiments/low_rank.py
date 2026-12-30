import argparse

import numpy as np
import scipy.sparse as sp

import sister_graphs as sg


def spread(g, c):
    X = np.zeros((g.v, g.v))
    s = np.array(g.S)
    for a, b, e in ((0, 1, 1), (2, 3, -1)):
        X[s[:, a], s[:, b]] = X[s[:, b], s[:, a]] = e*c
    return X


def square_basis(g, rotations):
    N, out = len(g.S), []
    for real, f, U in g.blocks(-1):
        X = sp.csr_matrix((f, (np.arange(N), g.o)), (N, len(g.reps)))@U
        out += [X] if real else [np.sqrt(2)*X.real, np.sqrt(2)*X.imag]
    T = np.hstack(out)
    w, U = np.linalg.eigh(T.T@T)
    keep = w > 1e-9*w[-1]
    T = T@(U[:, keep]/np.sqrt(w[keep]))
    if rotations:
        return T
    u, z, _ = np.linalg.svd(T.T@g.rotations().toarray().astype(float))
    return T@u[:, int((z > 1e-6*z[0]).sum()):]


def blocks(g, T):
    w, V = np.linalg.eigh(g.A.astype(float))
    lam = np.round(w).astype(int)
    low, middle = sorted(set(lam))[:2]
    F, E = V[:, lam == low], V[:, lam == middle]
    Z = np.array([(F.T@spread(g, T[:, i])@E).ravel() for i in range(T.shape[1])])
    return np.linalg.qr(Z.T)[0], F.shape[1], E.shape[1]


def tail(Q, a, b, r, steps, rng):
    x = Q@rng.normal(size=Q.shape[1])
    for _ in range(steps):
        p, z, q = np.linalg.svd(x.reshape(a, b), full_matrices=False)
        x = Q@(Q.T@((p[:, :r]*z[:r])@q[:r]).ravel())
        x /= np.linalg.norm(x)
    z = np.linalg.svd(x.reshape(a, b), compute_uv=False)
    return np.sqrt((z[r:]**2).sum())


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("graph", type=int)
    p.add_argument("ranks", type=int, nargs="+")
    p.add_argument("--rotations", action="store_true")
    p.add_argument("--steps", type=int, default=700)
    o = p.parse_args()
    g = sg.Graph(o.graph)
    Q, a, b = blocks(g, square_basis(g, o.rotations))
    d, rng = Q.shape[1], np.random.default_rng(0)
    forced = next(r for r in range(a+1) if (a-r)*(b-r) < d)
    print(f"G{g.n} dimension {d} in {a} by {b} blocks, some rank at most {forced}")
    for r in o.ranks:
        print(f"rank {r} relative tail {min(tail(Q, a, b, r, o.steps, rng) for _ in range(2)):.1e}")
