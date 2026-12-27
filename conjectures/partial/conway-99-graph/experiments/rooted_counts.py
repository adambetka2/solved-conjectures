import argparse
import os
import sys
import time

import igraph
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import subgraph_counts as sc

V, K = 99, 14

ROOTS = {
    "vertex": (1, []),
    "edge": (2, [(0, 1)]),
    "nonedge": (2, []),
    "triangle": (3, [(0, 1), (0, 2), (1, 2)]),
    "path": (3, [(0, 1), (1, 2)]),
}


def rooted_canon(n, edges, r):
    colors = [i + 1 if i < r else 0 for i in range(n)]
    g = igraph.Graph(n=n, edges=list(edges))
    perm = g.canonical_permutation(color=colors)
    lab = [0] * n
    for i, p in enumerate(perm):
        lab[p] = i
    order = sorted(range(r, n), key=lambda v: lab[v])
    final = list(range(n))
    for idx, v in enumerate(order):
        final[v] = r + idx
    key = (n, tuple(sorted(tuple(sorted((final[a], final[b]))) for a, b in edges)))
    return key, final


def rooted_levels(r, root_edges, nmax):
    root_key, _ = rooted_canon(r, root_edges, r)
    levels = [None] * r + [{root_key: None}]
    ext = {}
    for n in range(r, nmax):
        cur = {}
        for key in levels[n]:
            edges = key[1]
            adj = sc.adjacency(n, edges)
            table = {}
            for mask in range(1 << n):
                nbrs = [i for i in range(n) if (mask >> i) & 1]
                if not sc.admissible_extension(adj, nbrs):
                    continue
                ck, _ = rooted_canon(n + 1, list(edges) + [(a, n) for a in nbrs], r)
                cur[ck] = None
                table[mask] = ck
            ext[key] = table
        levels.append(cur)
    return root_key, levels, ext


def eliminate(r, root_key, levels, ext):
    value = {root_key: (1.0, {})}
    cores = []
    for n in range(r, len(levels) - 1):
        for key in sorted(levels[n + 1], key=lambda z: -len(z[1])):
            n1, edges = key
            adj = sc.adjacency(n1, edges)
            cands = [x for x in range(r, n1) if len(adj[x]) <= 2]
            if not cands:
                value[key] = (0.0, {len(cores): 1.0})
                cores.append(key)
                continue
            x = max(cands, key=lambda z: len(adj[z]))
            rest = [i for i in range(n1) if i != x]
            pos = {old: new for new, old in enumerate(rest)}
            sub_edges = [(pos[a], pos[b]) for a, b in edges if a != x and b != x]
            hk, lab = rooted_canon(n1 - 1, sub_edges, r)
            S = sorted(lab[pos[a]] for a in adj[x])
            need = sum(1 << a for a in S)
            hadj = sc.adjacency(n1 - 1, hk[1])
            t = sc.target(V, K, n1 - 1, hadj, tuple(S))
            c0, v0 = value[hk]
            const = t * c0
            vec = {j: t * a for j, a in v0.items()}
            seen_self = 0
            for mask, ck in ext[hk].items():
                if mask & need != need:
                    continue
                if ck == key:
                    seen_self += 1
                    continue
                c1, v1 = value[ck]
                const -= c1
                for j, a in v1.items():
                    vec[j] = vec.get(j, 0.0) - a
            if seen_self != 1:
                raise RuntimeError("defining equation does not contain the class once")
            value[key] = (const, vec)
    return value, cores


def lp(value, cores, objective, sense):
    keys = list(value.keys())
    d = len(cores)
    rows, cols, vals, h = [], [], [], []
    for i, key in enumerate(keys):
        const, vec = value[key]
        scale = max([abs(const)] + [abs(a) for a in vec.values()] + [1e-300])
        for j, a in vec.items():
            rows.append(i)
            cols.append(j)
            vals.append(-a / scale)
        h.append(const / scale)
    G = csr_matrix((vals, (rows, cols)), shape=(len(keys), d))
    c0, v0 = value[objective]
    c = np.zeros(d)
    for j, a in v0.items():
        c[j] = a
    res = linprog(sense * c, A_ub=G, b_ub=np.array(h), bounds=(None, None), method="highs")
    if res.status != 0:
        return None
    return c0 + float(c @ res.x)


def cmd_sizes(args):
    r, root_edges = ROOTS[args.root]
    t0 = time.time()
    root_key, levels, ext = rooted_levels(r, root_edges, args.total)
    print("root", args.root, "classes by number of vertices",
          [(n, len(levels[n])) for n in range(r, len(levels))], "time", round(time.time() - t0, 1), flush=True)
    value, cores = eliminate(r, root_key, levels, ext)
    print("free parameters", len(cores), "time", round(time.time() - t0, 1), flush=True)
    for name, n, edges in targets(r, args.root):
        if n > args.total:
            continue
        key, _ = rooted_canon(n, edges, r)
        if key not in value:
            print(name, "not present")
            continue
        lo = lp(value, cores, key, 1.0)
        hi = lp(value, cores, key, -1.0)
        print(name, "range", lo, hi, "time", round(time.time() - t0, 1), flush=True)


def targets(r, root):
    out = []
    if root == "triangle":
        out.append(("prisms on the triangle", 6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)]))
    if root == "vertex":
        out.append(("prisms through the vertex", 6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)]))
    if root == "edge":
        out.append(("prisms with the edge in a triangle", 6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)]))
        out.append(("prisms with the edge between the triangles", 6, [(0, 2), (0, 3), (2, 3), (1, 4), (1, 5), (4, 5), (0, 1), (2, 4), (3, 5)]))
    return out


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("sizes")
    s.add_argument("--root", default="triangle")
    s.add_argument("--total", type=int, default=8)
    s.set_defaults(fn=cmd_sizes)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
