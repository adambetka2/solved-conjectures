import argparse
import itertools
import os
import pickle
import sys
import time

import igraph
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import subgraph_counts as sc
import rooted_counts as rc

V, K = 99, 14


def nb_sets(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def is_bad(n, adj):
    for j in range(n):
        for i in range(j):
            common = len(adj[i] & adj[j])
            if common > (1 if i in adj[j] else 2):
                return True
    return False


def glue(s, fi, fj):
    a = fi[0] - s
    b = fj[0] - s
    adj_i = nb_sets(fi[0], fi[1])
    adj_j = nb_sets(fj[0], fj[1])
    roots = set(range(s))
    out = {}
    for t in range(0, min(a, b) + 1):
        for us in itertools.combinations(range(a), t):
            for ws in itertools.permutations(range(b), t):
                ok = True
                for u, w in zip(us, ws):
                    if (adj_i[s + u] & roots) != (adj_j[s + w] & roots):
                        ok = False
                        break
                if ok:
                    for x in range(t):
                        for y in range(x + 1, t):
                            if ((s + us[y]) in adj_i[s + us[x]]) != ((s + ws[y]) in adj_j[s + ws[x]]):
                                ok = False
                                break
                        if not ok:
                            break
                if not ok:
                    continue
                name = {}
                for u, w in zip(us, ws):
                    name[w] = s + u
                free_w = [w for w in range(b) if w not in ws]
                for idx, w in enumerate(free_w):
                    name[w] = s + a + idx
                free_u = [u for u in range(a) if u not in us]
                n = s + a + len(free_w)
                base = set(fi[1])
                for x, y in fj[1]:
                    xx = x if x < s else name[x - s]
                    yy = y if y < s else name[y - s]
                    base.add((min(xx, yy), max(xx, yy)))
                pairs = [(s + u, name[w]) for u in free_u for w in free_w]
                for bits in range(1 << len(pairs)):
                    edges = set(base)
                    for k2, (x, y) in enumerate(pairs):
                        if (bits >> k2) & 1:
                            edges.add((min(x, y), max(x, y)))
                    adj = nb_sets(n, edges)
                    if is_bad(n, adj):
                        continue
                    key = sc.canon(n, sorted(edges))
                    out[key] = out.get(key, 0) + 1
    return out


def brute_check():
    import random
    rng = random.Random(3)
    verts = [(i, j) for i in range(3) for j in range(3)]
    n = 9
    adj = [[False] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if x != y and (verts[x][0] == verts[y][0] or verts[x][1] == verts[y][1]):
                adj[x][y] = True
    def embeddings(m, edges, fixed):
        es = set(edges)
        res = []
        def rec(phi):
            i = len(phi)
            if i == m:
                res.append(tuple(phi))
                return
            for v in range(n):
                if v in phi:
                    continue
                if all(adj[phi[j]][v] == ((j, i) in es) for j in range(i)):
                    rec(phi + [v])
        rec(list(fixed))
        return res
    s = 3
    for sigma in [[(0, 1), (0, 2), (1, 2)], [(0, 1), (1, 2)], [(0, 1)], []]:
        root_key, levels, ext = rc.rooted_levels(s, sigma, s + 2)
        flags = list(levels[s + 2].keys())
        thetas = embeddings(s, sigma, [])
        for _ in range(12):
            fi = rng.choice(flags)
            fj = rng.choice(flags)
            lhs = sum(len(embeddings(fi[0], fi[1], th)) * len(embeddings(fj[0], fj[1], th)) for th in thetas)
            rhs = 0
            for key, mult in glue(s, fi, fj).items():
                rhs += mult * len(embeddings(key[0], key[1], []))
            if lhs != rhs:
                print("MISMATCH", sigma, fi, fj, lhs, rhs)
                return False
    print("product identity verified on the rook graph")
    return True


def build_blocks(sizes, value, limit, pick=-1):
    blocks = []
    autc = {}
    t0 = time.time()
    for s, a in sizes:
        levels = sc.enumerate_levels(s, K)
        for number, sigma in enumerate(levels[s]):
            if pick >= 0 and number != pick:
                continue
            root_key, lv, ext = rc.rooted_levels(s, list(sigma[1]), s + a)
            flags = list(lv[s + a].keys())
            if limit and len(flags) > limit:
                continue
            f = len(flags)
            mats = {}
            for i in range(f):
                for j in range(i, f):
                    for key, mult in glue(s, flags[i], flags[j]).items():
                        if key not in autc:
                            autc[key] = igraph.Graph(n=key[0], edges=list(key[1])).count_automorphisms()
                        mats.setdefault(key, []).append((i, j, mult * autc[key]))
            blocks.append((s, sigma, flags, mats))
            print("type on", s, "vertices with", len(sigma[1]), "edges: flags", f, "classes", len(mats),
                  "time", round(time.time() - t0, 1), flush=True)
    return blocks


def cmd_check(args):
    brute_check()


def cmd_build(args):
    sizes = [tuple(int(x) for x in item.split(":")) for item in args.sizes.split(",")]
    blocks = build_blocks(sizes, None, args.limit, args.pick)
    with open(args.out, "wb") as f:
        pickle.dump(blocks, f)
    print("blocks", len(blocks), "written to", args.out)


def count_table(nmax):
    levels = sc.enumerate_levels(nmax, K)
    value, cores, constraints = sc.triangular(levels, V, K, 0, 1)
    keys = list(value.keys())
    d = len(cores)
    C = np.array([float(value[k][0]) for k in keys])
    B = np.zeros((len(keys), d))
    for i, k in enumerate(keys):
        for j, a in value[k][1].items():
            B[i, j] = float(a)
    return keys, cores, C, B


def center(keys, C, B):
    from scipy.optimize import linprog
    d = B.shape[1]
    free = np.array([bool(np.any(B[i])) for i in range(len(keys))])
    mag = np.array([sc.magnitude(k, V, K) for k in keys])
    A = np.hstack([-B / mag[:, None], free[:, None].astype(float)])
    obj = np.zeros(d + 1)
    obj[d] = -1.0
    res = linprog(obj, A_ub=A, b_ub=C / mag, bounds=[(None, None)] * d + [(None, 1.0)], method="highs")
    if res.status != 0:
        raise RuntimeError("no centre")
    return res.x[:d], res.x[d]


def block_matrices(block, index, C, B, cref):
    s, sigma, flags, mats = block
    f = len(flags)
    d = B.shape[1]
    A0 = np.zeros((f, f))
    A = np.zeros((d, f, f))
    for key, entries in mats.items():
        r = index[key]
        for i, j, coef in entries:
            A0[i, j] += coef * C[r]
            A[:, i, j] += coef * B[r] * cref
            if i != j:
                A0[j, i] += coef * C[r]
                A[:, j, i] += coef * B[r] * cref
    return A0, A


def cmd_sdp(args):
    import cvxpy as cp
    t0 = time.time()
    keys, cores, C, B = count_table(9)
    index = {k: i for i, k in enumerate(keys)}
    d = B.shape[1]
    cmid, slack = center(keys, C, B)
    print("counts", len(keys), "free", d, "centre slack", slack, "time", round(time.time() - t0, 1), flush=True)
    cref = np.maximum(np.abs(cmid), 1.0)
    with open(args.blocks, "rb") as fh:
        blocks = pickle.load(fh)
    y = cp.Variable(d)
    y0 = cmid / cref
    rown = np.maximum(np.abs(C), np.abs(B * cref).max(axis=1))
    rown[rown == 0] = 1.0
    cons = [(C / rown) + (B * cref / rown[:, None]) @ y >= 0]
    used = 0
    worst = None
    for block in blocks:
        f = len(block[2])
        if f < 2 or (args.maxflags and f > args.maxflags) or (args.sizes and str(block[0]) not in args.sizes.split(",")):
            continue
        A0, A = block_matrices(block, index, C, B, cref)
        M0 = A0 + np.tensordot(y0, A, axes=1)
        dg = np.sqrt(np.maximum(np.diag(M0), 1e-30))
        sc_ = 1.0 / dg
        A0s = A0 * sc_[:, None] * sc_[None, :]
        As = A * sc_[None, :, None] * sc_[None, None, :]
        ev = np.linalg.eigvalsh(A0s + np.tensordot(y0, As, axes=1)).min()
        if worst is None or ev < worst:
            worst = ev
        flat = As.reshape(d, f * f).T
        expr = cp.reshape(A0s.reshape(f * f) + flat @ y, (f, f), order="C")
        cons.append(expr >> 0)
        used += 1
    print("blocks used", used, "smallest eigenvalue at the centre", worst, "time", round(time.time() - t0, 1), flush=True)
    pi = index[sc.prism_key()]
    obj = C[pi] + (B[pi] * cref) @ y
    for name, sense in (("max", cp.Maximize), ("min", cp.Minimize)):
        prob = cp.Problem(sense(obj / 1000.0), cons)
        try:
            prob.solve(solver=args.solver, verbose=False)
            print(name, "prisms:", prob.status, None if prob.value is None else prob.value * 1000.0,
                  "time", round(time.time() - t0, 1), flush=True)
        except Exception as exc:
            print(name, "solver failed:", str(exc)[:200], flush=True)


def lp_interior(keys, C, B, rounds, seed):
    from scipy.optimize import linprog
    rng = np.random.default_rng(seed)
    d = B.shape[1]
    mag = np.array([sc.magnitude(k, V, K) for k in keys])
    G = -B / mag[:, None]
    h = C / mag
    pts = []
    for _ in range(rounds):
        w = rng.normal(size=len(keys)) * (rng.random(len(keys)) < 0.02)
        obj = (w[:, None] * (B / mag[:, None])).sum(axis=0)
        res = linprog(obj, A_ub=G, b_ub=h, bounds=(None, None), method="highs")
        if res.status == 0:
            pts.append(res.x)
    return np.mean(pts, axis=0)


class Barrier:
    def __init__(self, Lmat, l0, blocks):
        self.L = Lmat
        self.l0 = l0
        self.blocks = blocks
        self.d = Lmat.shape[1]

    def slack(self, y):
        return self.L @ y + self.l0

    def feasible(self, y, tau):
        if np.any(self.slack(y) <= 0):
            return False
        for A0, A in self.blocks:
            F = A0 + np.tensordot(y, A, axes=1) + tau * np.eye(A0.shape[0])
            try:
                np.linalg.cholesky(F)
            except np.linalg.LinAlgError:
                return False
        return True

    def value(self, y, tau):
        sl = self.slack(y)
        if np.any(sl <= 0):
            return np.inf
        val = -np.log(sl).sum()
        for A0, A in self.blocks:
            F = A0 + np.tensordot(y, A, axes=1) + tau * np.eye(A0.shape[0])
            try:
                Lc = np.linalg.cholesky(F)
            except np.linalg.LinAlgError:
                return np.inf
            val -= 2.0 * np.log(np.diag(Lc)).sum()
        return val

    def derivatives(self, y, tau, with_tau):
        d = self.d
        n = d + (1 if with_tau else 0)
        g = np.zeros(n)
        H = np.zeros((n, n))
        sl = self.slack(y)
        inv = 1.0 / sl
        g[:d] -= self.L.T @ inv
        H[:d, :d] += (self.L * (inv ** 2)[:, None]).T @ self.L
        for A0, A in self.blocks:
            f = A0.shape[0]
            F = A0 + np.tensordot(y, A, axes=1) + tau * np.eye(f)
            Finv = np.linalg.inv(F)
            W = Finv @ A
            g[:d] -= np.trace(W, axis1=1, axis2=2)
            W1 = W.reshape(d, f * f)
            W2 = W.transpose(0, 2, 1).reshape(d, f * f)
            H[:d, :d] += W1 @ W2.T
            if with_tau:
                g[d] -= np.trace(Finv)
                H[d, d] += (Finv * Finv.T).sum()
                cross = (W1 * Finv.T.reshape(1, f * f)).sum(axis=1)
                H[:d, d] += cross
                H[d, :d] += cross
        return g, H

    def minimize(self, y, tau, lin, t, with_tau, iters, log):
        d = self.d
        n = d + (1 if with_tau else 0)
        for it in range(iters):
            g, H = self.derivatives(y, tau, with_tau)
            g = g + t * lin[:n]
            H = H + 1e-12 * np.trace(H) / n * np.eye(n)
            try:
                dx = -np.linalg.solve(H, g)
            except np.linalg.LinAlgError:
                dx = -np.linalg.lstsq(H, g, rcond=None)[0]
            dec = -g @ dx
            if dec < 1e-9:
                break
            x = np.concatenate([y, [tau]]) if with_tau else y.copy()
            f0 = t * (lin[:n] @ x) + self.value(y, tau)
            step = 1.0
            while step > 1e-12:
                xn = x + step * dx
                yn = xn[:d]
                tn = xn[d] if with_tau else tau
                fn = t * (lin[:n] @ xn) + self.value(yn, tn)
                if fn <= f0 - 0.25 * step * dec:
                    break
                step *= 0.5
            if step <= 1e-12:
                break
            y = yn
            tau = tn
        return y, tau


def reduce_block(A0, A, y_ref):
    f = A0.shape[0]
    M = A0 + np.tensordot(y_ref, A, axes=1)
    dg = np.abs(np.diag(M))
    live = dg > 0
    dg = np.sqrt(np.where(live, dg, 1.0))
    sc_ = 1.0 / dg
    A0 = A0 * sc_[:, None] * sc_[None, :]
    A = A * sc_[None, :, None] * sc_[None, None, :]
    stack = np.concatenate([A0[None], A]).reshape(-1, f)
    gram = stack.T @ stack
    w, U = np.linalg.eigh(gram)
    keep = w > 1e-9 * w.max()
    gap = (w[keep].min() / w.max(), (w[~keep].max() / w.max()) if np.any(~keep) else 0.0)
    U = U[:, keep]
    B0 = U.T @ A0 @ U
    Bk = np.matmul(U.T, np.matmul(A, U))
    return B0, Bk, f - U.shape[1], gap


def cmd_lmi(args):
    t0 = time.time()
    keys, cores, C, B = count_table(9)
    index = {k: i for i, k in enumerate(keys)}
    d = B.shape[1]
    cmid, slack = center(keys, C, B)
    print("centre slack", slack, flush=True)
    zero = [k for i, k in enumerate(keys) if not np.any(B[i]) and C[i] == 0]
    print("counts determined to be zero", len(zero), [(k[0], len(k[1])) for k in zero][:12], flush=True)
    cref = np.maximum(np.abs(cmid), 1.0)
    y = cmid / cref
    rows = [i for i in range(len(keys)) if np.any(B[i])]
    Lm = B[rows] * cref
    l0 = C[rows].copy()
    rown = np.maximum(np.abs(l0), np.abs(Lm).max(axis=1))
    Lm = Lm / rown[:, None]
    l0 = l0 / rown
    print("counts", len(keys), "free", d, "smallest scaled slack at the start", (Lm @ y + l0).min(),
          "time", round(time.time() - t0, 1), flush=True)
    with open(args.blocks, "rb") as fh:
        blocks = pickle.load(fh)
    sizes = args.sizes.split(",") if args.sizes else None
    red = []
    worst = 0.0
    removed = 0
    for block in blocks:
        f = len(block[2])
        if f < 2 or (args.maxflags and f > args.maxflags) or (sizes and str(block[0]) not in sizes):
            continue
        A0, A = block_matrices(block, index, C, B, cref)
        B0, Bk, k0, gap = reduce_block(A0, A, y)
        removed += k0
        if f >= 90:
            print("  type on", block[0], "vertices: patterns", f, "kept", B0.shape[0], "relative eigenvalues kept/dropped", gap, flush=True)
        if B0.shape[0] == 0:
            continue
        ev = np.linalg.eigvalsh(B0 + np.tensordot(y, Bk, axes=1)).min()
        worst = min(worst, ev)
        red.append((B0, Bk))
    print("blocks", len(red), "total size", sum(b[0].shape[0] for b in red), "kernel removed", removed,
          "smallest eigenvalue at the start", worst, "time", round(time.time() - t0, 1), flush=True)
    bar = Barrier(Lm, l0, red)
    pi = index[sc.prism_key()]
    objv = B[pi] * cref / 1000.0
    obj0 = C[pi] / 1000.0
    tau = max(0.0, -worst) + 1.0
    lin = np.zeros(d + 1)
    lin[d] = 1.0
    t = 1.0
    feasible = bar.feasible(y, 0.0)
    while not feasible and t < 1e9:
        y, tau = bar.minimize(y, tau, lin, t, True, 30, False)
        print("  phase one: weight", t, "tau", tau, "time", round(time.time() - t0, 1), flush=True)
        if tau < -1e-7 and bar.feasible(y, 0.0):
            feasible = True
            break
        t *= 5.0
    if not feasible:
        print("no strictly feasible point found; smallest tau", tau)
        return
    print("strictly feasible point found; prisms there", (obj0 + objv @ y) * 1000.0, flush=True)
    m = len(l0) + sum(b[0].shape[0] for b in red)
    for name, sign in (("max", -1.0), ("min", 1.0)):
        yy = y.copy()
        t = 1.0
        lin2 = np.concatenate([sign * objv, [0.0]])
        while t < args.tmax:
            yy, _ = bar.minimize(yy, 0.0, lin2, t, False, 40, False)
            val = (obj0 + objv @ yy) * 1000.0
            print("  ", name, "weight", t, "prisms", val, "gap at most", m / t * 1000.0, "time", round(time.time() - t0, 1), flush=True)
            t *= 4.0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.set_defaults(fn=cmd_check)
    b = sub.add_parser("build")
    b.add_argument("--sizes", default="7:1,5:2")
    b.add_argument("--limit", type=int, default=0)
    b.add_argument("--pick", type=int, default=-1)
    b.add_argument("--out", required=True)
    b.set_defaults(fn=cmd_build)
    d = sub.add_parser("sdp")
    d.add_argument("--blocks", required=True)
    d.add_argument("--maxflags", type=int, default=0)
    d.add_argument("--sizes", default="")
    d.add_argument("--solver", default="CLARABEL")
    d.set_defaults(fn=cmd_sdp)
    m = sub.add_parser("lmi")
    m.add_argument("--blocks", required=True)
    m.add_argument("--maxflags", type=int, default=0)
    m.add_argument("--sizes", default="")
    m.add_argument("--rounds", type=int, default=60)
    m.add_argument("--tmax", type=float, default=1e9)
    m.set_defaults(fn=cmd_lmi)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
