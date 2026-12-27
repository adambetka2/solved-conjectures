import argparse
import itertools
import math
import os
import sys
import time

import igraph
import numpy as np
from scipy.sparse import csr_matrix

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import subgraph_counts as sc
import kernel_cuts as kc
import hanging_model as hm

LAM, MU = 1, 2


class Frame:
    def __init__(self, m):
        self.m = m
        self.k = 2 * m
        self.np = 2 * m
        self.patterns = [(p, q) for p in range(1, self.np + 1) for q in range(p + 1, self.np + 1)
                         if (p - 1) // 2 != (q - 1) // 2]
        self.v = 1 + self.np + len(self.patterns)
        self.group = math.factorial(m) * 2 ** m
        base = [0] * (1 + self.np)
        for p in range(1, self.np + 1):
            base[0] |= 1 << p
            mate = p + 1 if p % 2 == 1 else p - 1
            base[p] = 1 | (1 << mate)
        self.base = base
        self.pmask = [(1 << p) | (1 << q) for p, q in self.patterns]

    def masks(self, pats, adj):
        r = 1 + self.np
        nb = list(self.base)
        for i, j in enumerate(pats):
            me = r + i
            mask = self.pmask[j]
            for a in range(1, r):
                if (mask >> a) & 1:
                    nb[a] |= 1 << me
            nb.append(mask | (adj[i] << r))
        return nb

    def admissible(self, nb):
        n = len(nb)
        for a in range(n):
            if nb[a].bit_count() > self.k:
                return False
            for b in range(a + 1, n):
                c = (nb[a] & nb[b]).bit_count()
                if c > (LAM if (nb[a] >> b) & 1 else MU):
                    return False
        return True

    def key(self, nb, distinct=False):
        n = len(nb)
        r = 1 + self.np
        edges = [(a, b) for a in range(n) for b in range(a + 1, n) if (nb[a] >> b) & 1]
        colors = [1] + [2] * self.np + ([3 + i for i in range(n - r)] if distinct else [3] * (n - r))
        return sc.canon(n, edges, colors), edges, colors


def extend(pats, adj, l, e):
    new_adj = [adj[i] | (((e >> i) & 1) << len(pats)) for i in range(len(pats))]
    new_adj.append(e)
    return pats + (l,), tuple(new_adj)


def build(frame, top, progress=True):
    t0 = time.time()
    root_key, _, _ = frame.key(frame.masks((), ()))
    levels = [{root_key: ((), ())}]
    ext = {}
    for t in range(top):
        cur = {}
        for key, (pats, adj) in levels[t].items():
            table = {}
            used = set(pats)
            for l in range(len(frame.patterns)):
                if l in used:
                    continue
                for e in range(1 << t):
                    npats, nadj = extend(pats, adj, l, e)
                    nb = frame.masks(npats, nadj)
                    if not frame.admissible(nb):
                        continue
                    ck, _, _ = frame.key(nb)
                    if ck not in cur:
                        cur[ck] = (npats, nadj)
                    table[(l, e)] = ck
            ext[key] = table
        levels.append(cur)
        if progress:
            print("configurations with", t + 1, "second neighbours:", len(cur), "time", round(time.time() - t0, 1), flush=True)
    return levels, ext


def identities(frame, levels, ext, index):
    rows = {}
    r = 1 + frame.np
    for t in range(len(levels) - 1):
        for key, (pats, adj) in levels[t].items():
            nb = frame.masks(pats, adj)
            n = len(nb)
            table = ext[key]
            me = index[key]
            for l in range(len(frame.patterns)):
                if l in pats:
                    continue
                row = {me: -1.0}
                for e in range(1 << t):
                    ck = table.get((l, e))
                    if ck is not None:
                        row[index[ck]] = row.get(index[ck], 0.0) + 1.0
                rows[tuple(sorted(row.items()))] = None
            subsets = [(a,) for a in range(r, n)] + [(a, b) for a in range(n) for b in range(max(a + 1, r), n)]
            for sub in subsets:
                if len(sub) == 1:
                    target = frame.k - nb[sub[0]].bit_count()
                else:
                    a, b = sub
                    target = (LAM if (nb[a] >> b) & 1 else MU) - (nb[a] & nb[b]).bit_count()
                row = {me: -float(target)}
                for (l, e), ck in table.items():
                    wmask = frame.pmask[l] | (e << r)
                    if all((wmask >> a) & 1 for a in sub):
                        row[index[ck]] = row.get(index[ck], 0.0) + 1.0
                row = {i: c for i, c in row.items() if c != 0.0}
                if row:
                    rows[tuple(sorted(row.items()))] = None
    rr, cc, vv = [], [], []
    for i, row in enumerate(rows):
        for j, c in row:
            rr.append(i)
            cc.append(j)
            vv.append(c)
    return csr_matrix((vv, (rr, cc)), shape=(len(rows), len(index)))


def blocks_for(frame, levels, ext, index, s):
    out = []
    r = 1 + frame.np
    for key, (pats, adj) in levels[s].items():
        nb = frame.masks(pats, adj)
        n = len(nb)
        table = ext[key]
        classes = sorted(table.keys())
        f = len(classes)
        one = np.array([index[table[c]] for c in classes], dtype=np.int64)
        rows, cols, ids, rels = [], [], [], []
        for i, (l, e) in enumerate(classes):
            npats, nadj = extend(pats, adj, l, e)
            for j in range(i + 1, f):
                l2, e2 = classes[j]
                if l2 == l:
                    continue
                for rel in (1, 0):
                    p2, a2 = extend(npats, nadj, l2, e2 | (rel << s))
                    nb2 = frame.masks(p2, a2)
                    if not frame.admissible(nb2):
                        continue
                    ck, _, _ = frame.key(nb2)
                    rows.append(i)
                    cols.append(j)
                    ids.append(index[ck])
                    rels.append(rel)
        member = np.zeros((n, f), dtype=bool)
        for i, (l, e) in enumerate(classes):
            wmask = frame.pmask[l] | (e << r)
            for a in range(n):
                if (wmask >> a) & 1:
                    member[a, i] = True
        rootrel = np.zeros((n, n), dtype=np.int64)
        for a in range(n):
            for b in range(n):
                rootrel[a, b] = 0 if a == b else (1 if (nb[a] >> b) & 1 else 2)
        out.append({"s": n, "f": f, "self": index[key], "one": one, "member": member, "rootrel": rootrel, "pats": classes,
                    "rows": np.array(rows, dtype=np.int64), "cols": np.array(cols, dtype=np.int64),
                    "ids": np.array(ids, dtype=np.int64), "rels": np.array(rels, dtype=np.int64)})
    return out


def reference(frame, levels, keys):
    dens = (frame.k - 2) / (len(frame.patterns) - 1)
    out = np.ones(len(keys))
    pos = 0
    for t in range(len(levels)):
        for key, (pats, adj) in levels[t].items():
            edges = sum(a.bit_count() for a in adj) // 2
            pairs = t * (t - 1) // 2
            out[pos] = dens ** edges * (1 - dens) ** (pairs - edges)
            pos += 1
    return out


def census(frame, adj, root, levels, index, top):
    nbrs = sorted(adj[root])
    fibres = []
    seen = set()
    for a in nbrs:
        if a in seen:
            continue
        b = [x for x in adj[a] if x in adj[root]][0]
        fibres.append((a, b))
        seen.update((a, b))
    point = {}
    for e, (a, b) in enumerate(fibres):
        point[a] = 1 + 2 * e
        point[b] = 2 + 2 * e
    where = {pq: i for i, pq in enumerate(frame.patterns)}
    second = {}
    for w in adj:
        if w == root or w in adj[root]:
            continue
        ps = sorted(point[x] for x in adj[w] if x in point)
        second[w] = where[(ps[0], ps[1])]
    verts = sorted(second)
    value = np.zeros(len(index))
    stab = {}
    for t in range(top + 1):
        for sub in itertools.combinations(verts, t):
            pats = tuple(second[w] for w in sub)
            adjm = tuple(sum(1 << j for j in range(t) if sub[j] in adj[sub[i]]) for i in range(t))
            nb = frame.masks(pats, adjm)
            ck, edges, colors = frame.key(nb)
            if ck not in stab:
                stab[ck] = igraph.Graph(n=len(nb), edges=edges).count_automorphisms(color=colors)
            value[index[ck]] += stab[ck] / frame.group
    return value


def setup(m, top):
    frame = Frame(m)
    levels, ext = build(frame, top)
    keys = [key for level in levels for key in level]
    index = {key: i for i, key in enumerate(keys)}
    return frame, levels, ext, keys, index


def cmd_verify(args):
    if args.graph == "rook":
        adj, m = hm.rook_graph(), 2
    else:
        adj, m = hm.golay_coset_graph(), 11
    frame, levels, ext, keys, index = setup(m, args.top)
    value = census(frame, adj, 0, levels, index, args.top)
    A = identities(frame, levels, ext, index)
    print("classes", len(keys), "identities", A.shape[0], "largest deviation of the true values from the identities",
          float(np.abs(A @ value).max()), "value of the empty configuration", value[0], flush=True)
    kers = kc.kernels(frame.v, frame.k, LAM, MU)
    ref = reference(frame, levels, keys)
    for s in range(0, args.top - 1):
        blocks = blocks_for(frame, levels, ext, index, s)
        kc.set_scales(blocks, ref)
        found, worst = kc.violations(blocks, kers, value, 1e-9, 3)
        print("types with", s, "second neighbours:", len(blocks), "smallest scaled eigenvalue", "%.3e" % worst, "violations", len(found), flush=True)


def cmd_feasible(args):
    frame, levels, ext, keys, index = setup(args.m, args.top)
    t0 = time.time()
    A = identities(frame, levels, ext, index)
    print("parameters", (frame.v, frame.k), "classes", len(keys), "identities", A.shape[0], "time", round(time.time() - t0, 1), flush=True)
    kers = kc.kernels(frame.v, frame.k, LAM, MU)
    ref = reference(frame, levels, keys)
    blocks = []
    for s in [int(x) for x in args.types.split(",") if x != ""]:
        blocks += blocks_for(frame, levels, ext, index, s)
    print("blocks", len(blocks), "largest", max([b["s"] + b["f"] for b in blocks] + [0]),
          "entries", sum(len(b["ids"]) for b in blocks), "time", round(time.time() - t0, 1), flush=True)
    d = len(keys)
    C = np.zeros(d)
    from scipy.sparse import identity
    B = identity(d, format="csr")
    beq = np.zeros(A.shape[0])
    first = csr_matrix(([1.0], ([0], [0])), shape=(1, d))
    from scipy.sparse import vstack
    Aeq = vstack([A, first]).tocsr()
    beq = np.concatenate([beq, [1.0]])
    if args.range:
        where = {pq: i for i, pq in enumerate(frame.patterns)}
        targets = {"same point, same two edges (a prism at the root)": (where[(1, 3)], where[(1, 4)]),
                   "opposite points on the same two edges": (where[(1, 3)], where[(2, 4)]),
                   "same point, third edge": (where[(1, 3)], where[(1, 5)]),
                   "opposite points, third edge": (where[(1, 3)], where[(2, 5)]),
                   "disjoint edges": (where[(1, 3)], where[(5, 7)])}
        for name, (l1, l2) in targets.items():
            nb = frame.masks((l1, l2), (2, 1))
            ck, _, _ = frame.key(nb)
            row = np.zeros(d)
            row[index[ck]] = 1.0
            out = []
            for sense in (1.0, -1.0):
                plain = kc.solve(keys, C, B, np.ones(d), [], kers, frame.v, frame.k, 1, args.tol, args.per_block,
                                 objective=(0.0, row), sense=sense, quiet=True, mag=ref, eq=(Aeq, beq), row_scale=ref)
                cut = kc.solve(keys, C, B, np.ones(d), blocks, kers, frame.v, frame.k, args.rounds, args.tol, args.per_block,
                               objective=(0.0, row), sense=sense, quiet=True, mag=ref, eq=(Aeq, beq), row_scale=ref)
                out.append((plain[0], None if plain[1] is None else round(plain[1][1], 6), cut[0], None if cut[1] is None else round(cut[1][1], 6)))
            print("probability that two non-neighbours are adjacent,", name + ":", "smallest", out[0], "largest", out[1], flush=True)
        return
    if args.ipm:
        kc.STATE["lp_method"] = "highs-ipm"
    if args.reduce:
        status, a, b = kc.reduce_faces(keys, C, B, np.ones(d), blocks, kers, ref, args.rounds, args.tol, 1e-9, eq=(Aeq, beq))
        print("verdict:", status, "; dimension of the remaining face" if status == "feasible" else "; equalities", a, "; cuts", b)
        return
    if args.sdp:
        status, tval, total = kc.solve_sdp(keys, C, B, np.ones(d), blocks, kers, ref, eq=(Aeq, beq), row_scale=ref)
        print("semidefinite programme: status", status, "largest common lower bound for the scaled eigenvalues", tval, "total size", total, flush=True)
        return
    status, point, cuts = kc.solve(keys, C, B, np.ones(d), blocks, kers, frame.v, frame.k, args.rounds, args.tol, args.per_block,
                                   mag=ref, eq=(Aeq, beq), row_scale=ref)
    print("verdict:", status, "with", len(cuts), "cuts")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    ve = sub.add_parser("verify")
    ve.add_argument("--graph", default="rook")
    ve.add_argument("--top", type=int, default=3)
    ve.set_defaults(fn=cmd_verify)
    fe = sub.add_parser("feasible")
    fe.add_argument("--m", type=int, default=7)
    fe.add_argument("--top", type=int, default=3)
    fe.add_argument("--types", default="1")
    fe.add_argument("--rounds", type=int, default=200)
    fe.add_argument("--tol", type=float, default=1e-6)
    fe.add_argument("--per-block", dest="per_block", type=int, default=3)
    fe.add_argument("--sdp", action="store_true")
    fe.add_argument("--range", action="store_true")
    fe.add_argument("--reduce", action="store_true")
    fe.add_argument("--ipm", action="store_true")
    fe.set_defaults(fn=cmd_feasible)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
