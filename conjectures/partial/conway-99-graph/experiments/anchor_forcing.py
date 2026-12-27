import argparse
import math
import random
import time
from multiprocessing import Pool

import numpy as np

import hanging_model as hm


def adjacency_matrix(adj):
    verts = sorted(adj, key=repr)
    index = {v: i for i, v in enumerate(verts)}
    m = np.zeros((len(verts), len(verts)))
    for v in verts:
        for w in adj[v]:
            m[index[v], index[w]] = 1.0
    return m


def projector_coefficients(k):
    root = int(round(math.sqrt(4 * k - 7)))
    r = (-1 + root) // 2
    s = (-1 - root) // 2
    den = (s - r) * (s - k)
    return (k - 2 + r * k) / den, (1 - 2 - r - k) / den, 2 / den, r, s


def independent_set(proj, rank, rng):
    order = list(range(proj.shape[0]))
    rng.shuffle(order)
    chosen = []
    basis = []
    for v in order:
        col = proj[:, v].copy()
        for b in basis:
            col -= (b @ col) * b
        norm = np.linalg.norm(col)
        if norm > 1e-7:
            basis.append(col / norm)
            chosen.append(v)
            if len(chosen) == rank:
                break
    return chosen


def cmd_anchor(args):
    rng = random.Random(args.seed)
    for name, adj, k in (("rook graph", hm.rook_graph(), 4), ("Golay coset graph", hm.golay_coset_graph(), 22)):
        a = adjacency_matrix(adj)
        n = a.shape[0]
        alpha, beta, gamma, r, s = projector_coefficients(k)
        proj = alpha * np.eye(n) + beta * a + gamma
        rank = int(round(np.trace(proj)))
        assert np.allclose(proj @ proj, proj) and np.allclose(a @ proj, s * proj)
        for trial in range(args.trials):
            anchor = independent_set(proj, rank, rng)
            rows = gamma + beta * a[anchor, :]
            for i, v in enumerate(anchor):
                rows[i, v] = alpha + gamma
            block = rows[:, anchor]
            rebuilt = rows.T @ np.linalg.solve(block, rows)
            recovered = np.rint((rebuilt - gamma) / beta)
            np.fill_diagonal(recovered, 0.0)
            given = rank * (rank - 1) // 2 + rank * (n - rank)
            rest = (n - rank) * (n - rank - 1) // 2
            print(name, "vertices", n, "anchor", rank, "pairs given", given, "pairs computed", rest,
                  "all computed pairs correct", bool((recovered == a).all()),
                  "largest rounding distance", float(np.abs((rebuilt - gamma) / beta - recovered)[~np.eye(n, dtype=bool)].max()))


class Model:
    def __init__(self, cls, need, t1, t0, initial):
        self.cls = cls.astype(np.float32)
        self.need = need.astype(np.float32)
        self.t1 = t1.astype(np.float32)
        self.t0 = t0.astype(np.float32)
        self.initial = initial
        self.n = initial.shape[0]
        self.off = ~np.eye(self.n, dtype=bool)

    def start(self):
        return self.initial.copy()

    def propagate(self, s):
        while True:
            one = s == 1
            und = s == -1
            o = one.astype(np.float32)
            m = (one | und).astype(np.float32)
            l1 = o @ self.cls.T
            u1 = m @ self.cls.T
            if (l1 > self.need).any() or (u1 < self.need).any():
                return False
            zero = (((l1 == self.need).astype(np.float32) @ self.cls) > 0) & und
            force = (((u1 == self.need).astype(np.float32) @ self.cls) > 0) & und
            c = o @ o
            u = m @ m
            dec0 = (s == 0) & self.off
            if (one & ((c > self.t1) | (u < self.t1))).any():
                return False
            if (dec0 & ((c > self.t0) | (u < self.t0))).any():
                return False
            can1 = (c <= self.t1) & (u >= self.t1)
            can0 = (c <= self.t0) & (u >= self.t0)
            if (und & ~can1 & ~can0).any():
                return False
            force |= und & can1 & ~can0
            zero |= und & can0 & ~can1
            low = ((one & (c == self.t1)) | (dec0 & (c == self.t0))).astype(np.float32)
            up = ((one & (u == self.t1)) | (dec0 & (u == self.t0))).astype(np.float32)
            zero |= ((low @ o) > 0) & und
            force |= ((up @ m) > 0) & und
            zero |= zero.T
            force |= force.T
            if (zero & force).any():
                return False
            if not zero.any() and not force.any():
                return True
            s[zero] = 0
            s[force] = 1


def hanging(k):
    pv = hm.pair_vertices(k)
    n = len(pv)
    cls = np.zeros((k, n))
    for i, w in enumerate(pv):
        cls[w[0], i] = 1
        cls[w[1], i] = 1
    need = np.zeros((n, k))
    for i, w in enumerate(pv):
        for p in range(k):
            need[i, p] = hm.need(w, p)
    share = cls.T @ cls
    initial = -np.ones((n, n), dtype=np.int8)
    np.fill_diagonal(initial, 0)
    return Model(cls, need, 1 - share, 2 - share, initial), pv


def tiling(grids):
    n = 9 * grids
    cls = np.zeros((grids, n))
    need = np.ones((n, grids))
    initial = -np.ones((n, n), dtype=np.int8)
    for v in range(n):
        cls[v // 9, v] = 1
        need[v, v // 9] = 4
        for w in range(n):
            if v // 9 == w // 9:
                p, q = v % 9, w % 9
                initial[v, w] = 1 if p != q and (p // 3 == q // 3 or p % 3 == q % 3) else 0
    return Model(cls, need, np.ones((n, n)), 2 * np.ones((n, n)), initial), None


def cmd_reveal(args):
    for name, adj in (("rook graph", hm.rook_graph()), ("Golay coset graph", hm.golay_coset_graph())):
        root = sorted(adj, key=repr)[0]
        k, edges, _ = hm.hang(adj, root)
        model, pv = hanging(k)
        index = {w: i for i, w in enumerate(pv)}
        truth = np.zeros((model.n, model.n), dtype=np.int8)
        for p, q in edges:
            truth[index[p], index[q]] = 1
            truth[index[q], index[p]] = 1
        s = model.start()
        assert model.propagate(s)
        revealed = 0
        start = time.time()
        for i in range(model.n):
            for j in range(i + 1, model.n):
                if s[i, j] == -1:
                    s[i, j] = truth[i, j]
                    s[j, i] = truth[i, j]
                    revealed += 1
                    assert model.propagate(s)
        total = model.n * (model.n - 1) // 2
        print(name, "pair vertices", model.n, "unknown pairs", total, "revealed", revealed,
              "forced", total - revealed, "matches the graph", bool((s == truth).all()),
              "seconds", round(time.time() - start, 1))


def build(kind, k):
    return hanging(k) if kind == "hanging" else tiling(11)


def dive(job):
    kind, k, seed = job
    rng = random.Random(seed)
    model, _ = build(kind, k)
    s = model.start()
    unknown = int((s == -1).sum()) // 2
    if not model.propagate(s):
        return {"levels": 0, "free": 0, "log_nodes": 0.0, "solution": None, "decided": 0}
    log_weight = 0.0
    log_nodes = 0.0
    levels = 0
    free = 0
    while True:
        und = s == -1
        if not und.any():
            return {"levels": levels, "free": free, "log_nodes": log_nodes, "solution": s.copy(), "decided": unknown}
        counts = und.sum(axis=1)
        rows = np.where(counts > 0)[0]
        w = int(rows[np.argmin(counts[rows])])
        z = int(np.argmax(und[w]))
        children = []
        for value in (1, 0):
            t = s.copy()
            t[w, z] = value
            t[z, w] = value
            if model.propagate(t):
                children.append(t)
        levels += 1
        if not children:
            return {"levels": levels, "free": free, "log_nodes": log_nodes, "solution": None,
                    "decided": unknown - int(und.sum()) // 2}
        if len(children) == 2:
            free += 1
        log_weight += math.log(len(children))
        log_nodes = float(np.logaddexp(log_nodes, log_weight))
        s = rng.choice(children)


def cmd_dives(args):
    jobs = [(args.kind, args.k, args.seed + i) for i in range(args.dives)]
    start = time.time()
    with Pool(args.procs) as pool:
        results = pool.map(dive, jobs, chunksize=4)
    levels = sorted(r["levels"] for r in results)
    free = sorted(r["free"] for r in results)
    decided = sorted(r["decided"] for r in results)
    logs = np.array([r["log_nodes"] for r in results])
    solutions = [r["solution"] for r in results if r["solution"] is not None]
    mid = len(results) // 2
    model, pv = build(args.kind, args.k)
    print(args.kind, "vertices in the model", model.n, "unknown pairs", int((model.initial == -1).sum()) // 2,
          "dives", len(results), "seconds", round(time.time() - start, 1))
    print("decisions before a dead end: min", levels[0], "median", levels[mid], "max", levels[-1])
    print("free decisions (both values survive): min", free[0], "median", free[mid], "max", free[-1])
    print("free decisions at the 90th and 99th percentile:", free[(9 * len(free)) // 10], free[(99 * len(free)) // 100])
    print("pairs decided at the dead end: min", decided[0], "median", decided[mid], "max", decided[-1])
    for part in sorted({max(1, len(logs) // 16), max(1, len(logs) // 4), len(logs)}):
        print("estimated nodes of the search tree from the first", part, "dives, log10:",
              round(float((np.logaddexp.reduce(logs[:part]) - math.log(part)) / math.log(10)), 1))
    print("median dive, log10:", round(float(np.median(logs)) / math.log(10), 1))
    print("dives that completed to a full solution", len(solutions))
    for sol in solutions[:1]:
        if args.kind == "hanging":
            edges = {(pv[i], pv[j]) for i in range(model.n) for j in range(i + 1, model.n) if sol[i, j] == 1}
            print("first solution passes the model check", hm.check_model(args.k, edges))
        else:
            a = (sol == 1).astype(np.int64)
            sq = a @ a
            ok = bool((a.sum(axis=1) == 14).all() and (sq[a == 1] == 1).all()
                      and (sq[(a == 0) & ~np.eye(model.n, dtype=bool)] == 2).all())
            print("first solution is a strongly regular graph with parameters (99,14,1,2):", ok)
        if args.out:
            np.savetxt(args.out, sol, fmt="%d")
            print("solution written to", args.out)


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    a = sub.add_parser("anchor")
    a.add_argument("--trials", type=int, default=3)
    a.add_argument("--seed", type=int, default=1)
    a.set_defaults(func=cmd_anchor)
    b = sub.add_parser("reveal")
    b.set_defaults(func=cmd_reveal)
    c = sub.add_parser("dives")
    c.add_argument("--kind", choices=["hanging", "tiling"], default="hanging")
    c.add_argument("--k", type=int, default=14)
    c.add_argument("--dives", type=int, default=64)
    c.add_argument("--seed", type=int, default=1)
    c.add_argument("--procs", type=int, default=8)
    c.add_argument("--out", default="")
    c.set_defaults(func=cmd_dives)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
