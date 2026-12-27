import argparse
import os
import sys
import time

import igraph
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def sigma_mask(A, n):
    out = A & 1
    for a in range(1, n, 2):
        if (A >> a) & 1:
            out |= 1 << (a + 1)
        if (A >> (a + 1)) & 1:
            out |= 1 << a
    return out


def orbit_canon(m, edges):
    n = 2 * m + 1
    aug = list(edges)
    for k in range(m):
        aug.append((1 + 2 * k, n + k))
        aug.append((2 + 2 * k, n + k))
    colors = [1] + [0] * (2 * m) + [2] * m
    g = igraph.Graph(n=n + m, edges=aug)
    perm = g.canonical_permutation(color=colors)
    lab = [0] * (n + m)
    for i, p in enumerate(perm):
        lab[p] = i
    order = sorted(range(m), key=lambda k: lab[n + k])
    new = [0] * n
    for idx, k in enumerate(order):
        a, b = 1 + 2 * k, 2 + 2 * k
        if lab[a] > lab[b]:
            a, b = b, a
        new[a] = 1 + 2 * idx
        new[b] = 2 + 2 * idx
    key = (m, tuple(sorted(tuple(sorted((new[x], new[y]))) for x, y in edges)))
    return key, new


def masks_of(n, edges):
    nb = [0] * n
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return nb


def extension_ok(n, nb, A, Abar):
    special = A & 1
    for a in range(n):
        c = (nb[a] & A).bit_count()
        if special and (Abar >> a) & 1:
            c += 1
        if c > (1 if (A >> a) & 1 else 2):
            return False
    if (A & Abar).bit_count() > (1 if special else 2):
        return False
    both = A | Abar
    vs = [a for a in range(n) if (both >> a) & 1]
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            a, b = vs[i], vs[j]
            extra = ((A >> a) & (A >> b) & 1) + ((Abar >> a) & (Abar >> b) & 1)
            if extra and (nb[a] & nb[b]).bit_count() + extra > (1 if (nb[a] >> b) & 1 else 2):
                return False
    return True


def extend(key, A):
    m, edges = key
    n = 2 * m + 1
    Abar = sigma_mask(A, n)
    new = list(edges)
    for a in range(n):
        if (A >> a) & 1:
            new.append((a, n))
        if (Abar >> a) & 1:
            new.append((a, n + 1))
    if A & 1:
        new.append((n, n + 1))
    return new


def levels_up_to(mmax, progress):
    root = (0, ())
    levels = [{root: None}]
    ext = {}
    t0 = time.time()
    for m in range(mmax):
        n = 2 * m + 1
        cur = {}
        for key in levels[m]:
            nb = masks_of(n, key[1])
            table = {}
            for A in range(1 << n):
                Abar = sigma_mask(A, n)
                if not extension_ok(n, nb, A, Abar):
                    continue
                ck, _ = orbit_canon(m + 1, extend(key, A))
                ck = cur.setdefault(ck, ck)
                table[A] = ck
            ext[key] = table
        levels.append(cur)
        if progress:
            print("orbits", m + 1, "classes", len(cur), "time", round(time.time() - t0, 1), flush=True)
    return levels, ext


def target(v, k, n, nb, S):
    if len(S) == 0:
        return v - n
    if len(S) == 1:
        return k - nb[S[0]].bit_count()
    a, b = S
    return (1 if (nb[a] >> b) & 1 else 2) - (nb[a] & nb[b]).bit_count()


def eliminate(v, k, levels, ext):
    value = {(0, ()): (1.0, {})}
    cores = []
    for m in range(len(levels) - 1):
        for key in sorted(levels[m + 1], key=lambda z: -len(z[1])):
            m1, edges = key
            n1 = 2 * m1 + 1
            nb = masks_of(n1, edges)
            best = None
            for o in range(m1):
                x = 1 + 2 * o
                rest = nb[x] & ~(1 << (x + 1))
                dg = rest.bit_count()
                if dg <= 2 and (best is None or dg > best[0]):
                    best = (dg, o, rest)
            if best is None:
                value[key] = (0.0, {len(cores): 1.0})
                cores.append(key)
                continue
            dg, o, rest = best
            x = 1 + 2 * o
            keep = [w for w in range(n1) if w != x and w != x + 1]
            pos = {old: new for new, old in enumerate(keep)}
            sub = [(pos[a], pos[b]) for a, b in edges if a in pos and b in pos]
            fk, lab = orbit_canon(m1 - 1, sub)
            S = sorted(lab[pos[w]] for w in range(n1) if (rest >> w) & 1)
            need = sum(1 << a for a in S)
            nf = 2 * (m1 - 1) + 1
            fnb = masks_of(nf, fk[1])
            t = target(v, k, nf, fnb, S)
            c0, v0 = value[fk]
            const = t * c0
            vec = {j: t * a for j, a in v0.items()}
            own = 0
            for A, ck in ext[fk].items():
                if A & need != need:
                    continue
                if ck == key:
                    own += 1
                    continue
                c1, v1 = value[ck]
                const -= c1
                for j, a in v1.items():
                    vec[j] = vec.get(j, 0.0) - a
            if own != 1:
                raise RuntimeError("the class does not occur exactly once in its equation")
            value[key] = (const, vec)
    return value, cores


def feasibility(value, cores):
    keys = list(value.keys())
    d = len(cores)
    if d == 0:
        bad = [(k, value[k][0]) for k in keys if value[k][0] < -1e-6]
        return (len(bad) == 0), bad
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
    res = linprog(np.zeros(d), A_ub=G, b_ub=np.array(h), bounds=(None, None), method="highs")
    return res.status == 0, res.status


def cmd_run(args):
    t0 = time.time()
    levels, ext = levels_up_to(args.orbits, True)
    for mm in range(1, args.orbits + 1):
        value, cores = eliminate(args.v, args.k, levels[: mm + 1], ext)
        negative = [(key, c) for key, (c, vec) in value.items() if not vec and c < -1e-6]
        ok, info = feasibility(value, cores)
        print("parameters", (args.v, args.k), "orbits", mm, "classes", len(value), "free", len(cores),
              "determined negative", len(negative), "feasible", ok, info if not ok else "",
              "time", round(time.time() - t0, 1), flush=True)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--v", type=int, default=99)
    r.add_argument("--k", type=int, default=14)
    r.add_argument("--orbits", type=int, default=3)
    r.set_defaults(fn=cmd_run)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
