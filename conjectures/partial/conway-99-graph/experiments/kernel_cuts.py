import argparse
import itertools
import math
import multiprocessing as mp
import os
import sys
import time

import igraph
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, identity, vstack

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import subgraph_counts as sc

STATE = {}


def eigenvalues(k, lam, mu):
    disc = (lam - mu) ** 2 + 4 * (k - mu)
    root = math.isqrt(disc)
    if root * root != disc:
        raise ValueError("eigenvalues are not integers")
    return ((lam - mu) + root) // 2, ((lam - mu) - root) // 2


def kernels(v, k, lam, mu):
    out = [("trivial", (1, 1, 1))]
    for theta in eigenvalues(k, lam, mu):
        a = (k * (v - k - 1), theta * (v - k - 1), -(1 + theta) * k)
        g = math.gcd(math.gcd(abs(a[0]), abs(a[1])), abs(a[2]))
        out.append(("eigenvalue %d" % theta, (a[0] // g, a[1] // g, a[2] // g)))
    return out


def setup(v, k, lam, mu, top):
    sc.LAM, sc.MU = lam, mu
    t0 = time.time()
    levels = sc.enumerate_levels(top, k)
    const, sparse, cores = sc.triangular_fast(levels, v, k)
    keys = list(const.keys())
    index = {key: i for i, key in enumerate(keys)}
    d = len(cores)
    lengths = np.array([len(sparse[key][0]) for key in keys], dtype=np.int64)
    indptr = np.zeros(len(keys) + 1, dtype=np.int64)
    np.cumsum(lengths, out=indptr[1:])
    indices = np.empty(indptr[-1], dtype=np.int32)
    data = np.empty(indptr[-1])
    C = np.empty(len(keys))
    for r, key in enumerate(keys):
        idx, val = sparse[key]
        indices[indptr[r]:indptr[r + 1]] = idx
        data[indptr[r]:indptr[r + 1]] = val
        C[r] = float(const[key])
    B = csr_matrix((data, indices, indptr), shape=(len(keys), d))
    aut = np.array([float(igraph.Graph(n=key[0], edges=list(key[1])).count_automorphisms()) for key in keys])
    dens = k / (v - 1)
    nat = np.array([math.perm(v, key[0]) / aut[i] * dens ** len(key[1]) * (1 - dens) ** (key[0] * (key[0] - 1) // 2 - len(key[1]))
                    for i, key in enumerate(keys)])
    if d:
        from scipy.sparse import diags
        B = (B @ diags(np.array([nat[index[key]] for key in cores]))).tocsr()
    STATE["nat"] = nat
    print("parameters", (v, k, lam, mu), "graphs", len(keys), "free counts", d, "time", round(time.time() - t0, 1), flush=True)
    return levels, keys, index, cores, C, B, aut


def type_block(item):
    s, key = item
    kmax = STATE["k"]
    index = STATE["index"]
    edges = list(key[1])
    adj = sc.adjacency(s, edges)
    pats = []
    for mask in range(1 << s):
        nb = [i for i in range(s) if (mask >> i) & 1]
        if len(nb) > kmax or any(len(adj[a]) + 1 > kmax for a in nb):
            continue
        if not sc.admissible_extension(adj, nb):
            continue
        pats.append(nb)
    f = len(pats)
    one = np.array([index[sc.canon(s + 1, edges + [(a, s) for a in nb])] for nb in pats], dtype=np.int64)
    rows, cols, ids, rels = [], [], [], []
    for i in range(f):
        e1 = edges + [(a, s) for a in pats[i]]
        adj1 = sc.adjacency(s + 1, e1)
        for j in range(i, f):
            for rel in (1, 0):
                nb = pats[j] + ([s] if rel else [])
                if len(nb) > kmax or any(len(adj1[a]) + 1 > kmax for a in nb):
                    continue
                if not sc.admissible_extension(adj1, nb):
                    continue
                ck = sc.canon(s + 2, e1 + [(a, s + 1) for a in nb])
                rows.append(i)
                cols.append(j)
                ids.append(index[ck])
                rels.append(rel)
    member = np.zeros((s, f), dtype=bool)
    for i, nb in enumerate(pats):
        for a in nb:
            member[a, i] = True
    rootrel = np.zeros((s, s), dtype=np.int64)
    for a in range(s):
        for b in range(s):
            rootrel[a, b] = 0 if a == b else (1 if b in adj[a] else 2)
    return {"s": s, "f": f, "self": index[key], "one": one, "member": member, "rootrel": rootrel, "pats": pats,
            "rows": np.array(rows, dtype=np.int64), "cols": np.array(cols, dtype=np.int64),
            "ids": np.array(ids, dtype=np.int64), "rels": np.array(rels, dtype=np.int64)}


def build_blocks(levels, index, k, s, procs, pairs=False):
    STATE["k"] = k
    STATE["index"] = index
    items = [(s, key) for key in levels[s]]
    t0 = time.time()
    fn = pair_block if pairs else type_block
    if procs > 1:
        with mp.get_context("fork").Pool(procs) as pool:
            blocks = pool.map(fn, items, chunksize=1)
    else:
        blocks = [fn(item) for item in items]
    print("pair" if pairs else "single", "types on", s, "vertices:", len(blocks), "largest block", max(b["f"] + (0 if pairs else b["s"]) for b in blocks),
          "entries", sum(len(b["ids"]) for b in blocks), "time", round(time.time() - t0, 1), flush=True)
    return blocks


def slot_maps(s, m):
    out = []
    def rec(i, cur, used):
        if i == 4:
            if used == m:
                out.append(tuple(cur))
            return
        for r in range(s):
            rec(i + 1, cur + [r], used)
        for t in range(min(used + 1, m)):
            rec(i + 1, cur + [s + t], max(used, t + 1))
    rec(0, [], 0)
    return out


def pair_block(item):
    s, key = item
    kmax = STATE["k"]
    index = STATE["index"]
    lam, mu = sc.LAM, sc.MU
    edges = list(key[1])
    base = [0] * s
    for a, b in edges:
        base[a] |= 1 << b
        base[b] |= 1 << a
    pats = []
    for mask in range(1 << s):
        nb = [i for i in range(s) if (mask >> i) & 1]
        if len(nb) > kmax or any(bin(base[a]).count("1") + 1 > kmax for a in nb):
            continue
        if not sc.admissible_extension(sc.adjacency(s, edges), nb):
            continue
        pats.append(mask)
    maps = [slot_maps(s, m) for m in range(5)]
    classes = {}
    acc = {}
    def class_id(c1, c2, rho):
        ck = (c1, c2, rho)
        if ck not in classes:
            classes[ck] = len(classes)
        return classes[ck]
    def relation(adjm, a, b):
        if a == b:
            return 0
        return 1 if (adjm[a] >> b) & 1 else 2
    def emit(adjm, m, pat_of):
        n = s + m
        e = [(a, b) for a in range(n) for b in range(a + 1, n) if (adjm[a] >> b) & 1]
        kid = index[sc.canon(n, e)]
        def cls(x):
            return ("r", x) if x < s else ("p", pat_of[x - s])
        for sm in maps[m]:
            x1, x2, w1, w2 = sm
            f1 = class_id(cls(x1), cls(x2), relation(adjm, x1, x2))
            f2 = class_id(cls(w1), cls(w2), relation(adjm, w1, w2))
            ek = (f1, f2, relation(adjm, x1, w1), relation(adjm, x2, w2), kid)
            acc[ek] = acc.get(ek, 0) + 1
    def admissible(adjm, n, nbmask):
        if bin(nbmask).count("1") > kmax:
            return False
        for a in range(n):
            c = bin(adjm[a] & nbmask).count("1")
            if (nbmask >> a) & 1:
                if c > lam or bin(adjm[a]).count("1") + 1 > kmax:
                    return False
            elif c > mu:
                return False
        nb = [a for a in range(n) if (nbmask >> a) & 1]
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                a, b = nb[i], nb[j]
                c = bin(adjm[a] & adjm[b]).count("1") + 1
                if c > (lam if (adjm[a] >> b) & 1 else mu):
                    return False
        return True
    def grow(adjm, m, pat_of):
        emit(adjm, m, pat_of)
        if m == 4:
            return
        n = s + m
        for pi, pm in enumerate(pats):
            for extra in range(1 << m):
                nbmask = pm | (extra << s)
                if not admissible(adjm, n, nbmask):
                    continue
                new = list(adjm)
                for a in range(n):
                    if (nbmask >> a) & 1:
                        new[a] |= 1 << n
                new.append(nbmask)
                grow(new, m + 1, pat_of + [pi])
    grow(list(base), 0, [])
    f = len(classes)
    ek = list(acc.keys())
    arr = np.array(ek, dtype=np.int64).reshape(-1, 5)
    names = [None] * f
    for ck, i in classes.items():
        names[i] = ck
    return {"kind": "pair", "s": s, "f": f, "self": index[key], "names": names, "pats": pats,
            "rows": arr[:, 0], "cols": arr[:, 1], "r1": arr[:, 2], "r2": arr[:, 3], "ids": arr[:, 4],
            "mult": np.array([acc[e] for e in ek], dtype=float)}


def assemble_pair(block, alphas, autn):
    f = block["f"]
    ta = np.array(alphas[0], dtype=float)
    tb = np.array(alphas[1], dtype=float)
    M = np.zeros((f, f))
    np.add.at(M, (block["rows"], block["cols"]), ta[block["r1"]] * tb[block["r2"]] * block["mult"] * autn[block["ids"]])
    return M


def cut_weights_pair(block, alphas, u, nkeys):
    ta = np.array(alphas[0], dtype=float)
    tb = np.array(alphas[1], dtype=float)
    w = np.zeros(nkeys)
    np.add.at(w, block["ids"], ta[block["r1"]] * tb[block["r2"]] * block["mult"] * u[block["rows"]] * u[block["cols"]])
    return w


def kernel_list(block, kers):
    if block.get("kind") == "pair":
        out = []
        for i in range(len(kers)):
            for j in range(i, len(kers)):
                out.append((kers[i][1], kers[j][1]))
        return out
    return [kk[1] for kk in kers]


def matrix(block, spec, autn):
    if block.get("kind") == "pair":
        return assemble_pair(block, spec, autn)
    return assemble(block, spec, autn)


def weights(block, spec, u, nkeys):
    if block.get("kind") == "pair":
        return cut_weights_pair(block, spec, u, nkeys)
    return cut_weights(block, spec, u, nkeys)


def assemble(block, alpha, autn):
    s, f = block["s"], block["f"]
    aeq, aadj, anon = alpha
    M = np.zeros((s + f, s + f))
    emb = autn[block["self"]]
    table = np.array([aeq, aadj, anon], dtype=float)
    M[:s, :s] = table[block["rootrel"]] * emb
    dvec = autn[block["one"]]
    cross = np.where(block["member"], aadj, anon) * dvec[None, :]
    M[:s, s:] = cross
    M[s:, :s] = cross.T
    T = np.zeros((f, f))
    w = np.where(block["rels"] == 1, aadj, anon) * autn[block["ids"]]
    np.add.at(T, (block["rows"], block["cols"]), w)
    T = T + T.T - np.diag(np.diag(T))
    T[np.arange(f), np.arange(f)] += aeq * dvec
    M[s:, s:] = T
    return M


def cut_weights(block, alpha, u, nkeys):
    s, f = block["s"], block["f"]
    aeq, aadj, anon = alpha
    w = np.zeros(nkeys)
    table = np.array([aeq, aadj, anon], dtype=float)
    ur, up = u[:s], u[s:]
    w[block["self"]] += ur @ (table[block["rootrel"]] @ ur)
    cross = np.where(block["member"], aadj, anon)
    np.add.at(w, block["one"], 2.0 * (ur @ cross) * up + aeq * up * up)
    coef = np.where(block["rels"] == 1, aadj, anon) * up[block["rows"]] * up[block["cols"]]
    coef = np.where(block["rows"] == block["cols"], coef, 2.0 * coef)
    np.add.at(w, block["ids"], coef)
    return w


def set_scales(blocks, reference):
    for block in blocks:
        spec = ((1, 1, 1), (1, 1, 1)) if block.get("kind") == "pair" else (1, 1, 1)
        M = matrix(block, spec, reference)
        block["scale"] = np.sqrt(np.maximum(np.diag(M), 1e-300))


def violations(blocks, kers, autn, tol, per_block):
    found = []
    worst = 0.0
    for b, block in enumerate(blocks):
        dg = block["scale"]
        for alpha in kernel_list(block, kers):
            M = matrix(block, alpha, autn)
            Ms = M / dg[:, None] / dg[None, :]
            vals, vecs = np.linalg.eigh(Ms)
            worst = min(worst, vals[0])
            for t in range(min(per_block, len(vals))):
                if vals[t] < -tol:
                    found.append((vals[t], b, alpha, vecs[:, t] / dg))
    return found, worst


def lp_rows(keys, C, B, v, k, mag=None, row_scale=None):
    if mag is None:
        mag = np.array([sc.magnitude(key, v, k) for key in keys])
    lengths = np.diff(B.indptr)
    scale = np.maximum(np.abs(C), 1e-300)
    if B.shape[1]:
        absB = abs(B)
        scale = np.maximum(scale, absB.max(axis=1).toarray().ravel())
    scale = np.maximum(scale, 1e-300)
    if row_scale is not None:
        scale = np.asarray(row_scale, dtype=float)
    from scipy.sparse import diags
    G = diags(1.0 / scale) @ B
    h = C / scale
    free = (lengths > 0).astype(float)
    return G.tocsr(), h, free, mag


def solve(keys, C, B, aut, blocks, kers, v, k, rounds, tol, per_block, objective=None, sense=1.0, quiet=False, mag=None,
          eq=None, row_scale=None, skip=None):
    d = B.shape[1]
    G, h, free, mag = lp_rows(keys, C, B, v, k, mag, row_scale)
    if skip is not None:
        free = free.copy()
        free[skip] = 0
    A_eq = None
    b_eq = None
    if eq is not None:
        A_eq = hstack([eq[0], csr_matrix((eq[0].shape[0], 1))]).tocsr()
        b_eq = eq[1]
    if (h[free == 0] < 0).any():
        print("a determined count is negative")
        return "infeasible", None, []
    cut_rows = []
    cut_rhs = []
    cut_info = []
    t0 = time.time()
    set_scales(blocks, aut * mag)
    use = np.where(free > 0)[0]
    Gu = G[use]
    hu = h[use]
    for it in range(rounds):
        if objective is None:
            A = hstack([-Gu, csr_matrix(np.ones((len(use), 1)))]).tocsr()
            b = hu.copy()
            obj = np.zeros(d + 1)
            obj[d] = -1.0
            bounds = [(None, None)] * d + [(None, 1.0)]
        else:
            A = hstack([-Gu, csr_matrix((len(use), 1))]).tocsr()
            b = hu.copy()
            obj = np.concatenate([sense * objective[1], [0.0]])
            bounds = [(None, None)] * d + [(0.0, 0.0)]
        if cut_rows:
            Acut = hstack([-csr_matrix(np.array(cut_rows)), csr_matrix((len(cut_rows), 1))]).tocsr()
            A = vstack([A, Acut]).tocsr()
            b = np.concatenate([b, np.array(cut_rhs)])
        res = linprog(obj, A_ub=A, b_ub=b, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if res.status == 2:
            if not quiet:
                print("round", it, "cuts", len(cut_rows), "the linear programme has no solution", "time", round(time.time() - t0, 1), flush=True)
            return "infeasible", None, list(zip(cut_rows, cut_rhs))
        if res.status != 0:
            print("round", it, "solver status", res.status, res.message[:80], flush=True)
            return "unknown", None, list(zip(cut_rows, cut_rhs))
        y = res.x[:d]
        n = C + B @ y
        if objective is None and res.x[d] < -1e-6:
            if not quiet:
                print("round", it, "cuts", len(cut_rows), "largest uniform slack", float(res.x[d]), "is negative: no solution",
                      "time", round(time.time() - t0, 1), flush=True)
            dual = -res.ineqlin.marginals
            STATE["certificate"] = {"use": use, "row_dual": dual[:len(use)], "cut_dual": dual[len(use):],
                                    "cut_info": cut_info, "slack": float(res.x[d]), "scale_rows": None}
            return "infeasible", None, list(zip(cut_rows, cut_rhs))
        found, worst = violations(blocks, kers, aut * n, tol, per_block)
        value = None if objective is None else objective[0] + objective[1] @ y
        if not quiet:
            print("round", it, "cuts", len(cut_rows), "slack" if objective is None else "objective",
                  round(float(res.x[d]), 6) if objective is None else value, "smallest scaled eigenvalue", "%.3e" % worst,
                  "violated", len(found), "time", round(time.time() - t0, 1), flush=True)
        if not found:
            return "feasible", (y, value), list(zip(cut_rows, cut_rhs))
        for val, b_id, alpha, u in found:
            w = weights(blocks[b_id], alpha, u, len(keys)) * aut
            row = B.T @ w
            const = float(w @ C)
            norm = max(abs(const), float(np.abs(row).max()) if d else 0.0, 1e-300)
            cut_rows.append(row / norm)
            cut_rhs.append(const / norm)
            cut_info.append((b_id, alpha, u, norm))
    return "unknown", None, list(zip(cut_rows, cut_rhs))


def block_operator(block, spec, nkeys, aut):
    from scipy.sparse import coo_matrix
    if block.get("kind") == "pair":
        raise ValueError("pair blocks are not supported here")
    s, f = block["s"], block["f"]
    size = s + f
    dg = block["scale"]
    aeq, aadj, anon = spec
    table = np.array([aeq, aadj, anon], dtype=float)
    rr, kk, vv = [], [], []
    def put(a, b, key, val):
        rr.append(a * size + b)
        kk.append(key)
        vv.append(val / (dg[a] * dg[b]))
    for a in range(s):
        for b in range(s):
            put(a, b, block["self"], table[block["rootrel"][a, b]])
    for i in range(f):
        key = int(block["one"][i])
        for a in range(s):
            val = aadj if block["member"][a, i] else anon
            put(a, s + i, key, val)
            put(s + i, a, key, val)
        put(s + i, s + i, key, aeq)
    for r, c, idx, rel in zip(block["rows"], block["cols"], block["ids"], block["rels"]):
        val = aadj if rel == 1 else anon
        put(s + int(r), s + int(c), int(idx), val)
        if r != c:
            put(s + int(c), s + int(r), int(idx), val)
    L = coo_matrix((vv, (rr, kk)), shape=(size * size, nkeys)).tocsr()
    return L @ coo_matrix((aut, (range(nkeys), range(nkeys))), shape=(nkeys, nkeys)).tocsr(), size


def solve_sdp(keys, C, B, aut, blocks, kers, mag, solver="CLARABEL", verbose=False, eq=None, row_scale=None):
    import cvxpy as cp
    d = B.shape[1]
    set_scales(blocks, aut * mag)
    G, h, free, _ = lp_rows(keys, C, B, 0, 0, mag, row_scale)
    use = np.where(free > 0)[0]
    scale_y = np.maximum(np.abs(np.asarray(B.T @ (1.0 / np.maximum(np.abs(C), 1.0)))).ravel(), 1e-300)
    y = cp.Variable(d)
    t = cp.Variable()
    cons = [G[use] @ y + h[use] >= 0, t <= 1]
    if eq is not None:
        cons.append(eq[0] @ y == eq[1])
    total = 0
    for block in blocks:
        for spec in kernel_list(block, kers):
            L, size = block_operator(block, spec, len(keys), aut)
            const = (L @ C).reshape(size, size)
            lin = (L @ B).tocsr()
            expr = cp.reshape(lin @ y, (size, size), order="C") + const
            cons.append(expr - t * np.eye(size) >> 0)
            total += size
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=solver, verbose=verbose)
    return prob.status, (None if t.value is None else float(t.value)), total


def orbit_blocks(oc, levels, ext, index, s):
    blocks = []
    for key in levels[s]:
        n = 2 * s + 1
        nb = oc.masks_of(n, key[1])
        pats = sorted(ext[key].keys())
        f = len(pats)
        where = {A: i for i, A in enumerate(pats)}
        one = np.array([index[ext[key][A]] for A in pats], dtype=np.int64)
        rows, cols, ids, rels = [], [], [], []
        for i, A in enumerate(pats):
            Abar = oc.sigma_mask(A, n)
            if Abar in where and where[Abar] >= i:
                rows.append(i)
                cols.append(where[Abar])
                ids.append(index[ext[key][A]])
                rels.append(1 if A & 1 else 0)
            ck, lab = oc.orbit_canon(s + 1, oc.extend(key, A))
            table = ext[ck]
            for j in range(i, f):
                Bm = pats[j]
                for e1 in (0, 1):
                    for e2 in (0, 1):
                        A2 = Bm | (e1 << n) | (e2 << (n + 1))
                        moved = 0
                        for a in range(n + 2):
                            if (A2 >> a) & 1:
                                moved |= 1 << lab[a]
                        hit = table.get(moved)
                        if hit is None:
                            continue
                        rows.append(i)
                        cols.append(j)
                        ids.append(index[hit])
                        rels.append(e1)
        member = np.zeros((n, f), dtype=bool)
        for i, A in enumerate(pats):
            for a in range(n):
                if (A >> a) & 1:
                    member[a, i] = True
        rootrel = np.zeros((n, n), dtype=np.int64)
        for a in range(n):
            for b in range(n):
                rootrel[a, b] = 0 if a == b else (1 if (nb[a] >> b) & 1 else 2)
        blocks.append({"s": n, "f": f, "self": index[key], "one": one, "member": member, "rootrel": rootrel, "pats": pats,
                       "rows": np.array(rows, dtype=np.int64), "cols": np.array(cols, dtype=np.int64),
                       "ids": np.array(ids, dtype=np.int64), "rels": np.array(rels, dtype=np.int64)})
    return blocks


def orbit_setup(v, k, orbits):
    import orbit_counts as oc
    t0 = time.time()
    levels, ext = oc.levels_up_to(orbits, False)
    value, cores = oc.eliminate(v, k, levels, ext)
    keys = list(value.keys())
    index = {key: i for i, key in enumerate(keys)}
    d = len(cores)
    C = np.array([value[key][0] for key in keys])
    rows, cols, vals = [], [], []
    for i, key in enumerate(keys):
        for j, a in value[key][1].items():
            rows.append(i)
            cols.append(j)
            vals.append(a)
    B = csr_matrix((vals, (rows, cols)), shape=(len(keys), d))
    print("involution model for", (v, k), "orbits", orbits, "classes", len(keys), "free counts", d, "time", round(time.time() - t0, 1), flush=True)
    return oc, levels, ext, keys, index, cores, C, B


def orbit_reference(oc, keys, v, k):
    out = np.ones(len(keys))
    for i, key in enumerate(keys):
        m, edges = key
        nb = oc.masks_of(2 * m + 1, edges)
        est = 1.0
        for o in range(m):
            x = 1 + 2 * o
            c = (nb[x] & ((1 << x) - 1)).bit_count()
            est *= v if c == 0 else (k if c == 1 else (1.5 if c == 2 else 0.2))
        out[i] = max(est, 1.0)
    return out


def row_weights(block, alpha, u, nkeys):
    s, f = block["s"], block["f"]
    aeq, aadj, anon = alpha
    table = np.array([aeq, aadj, anon], dtype=float)
    W = np.zeros((s + f, nkeys))
    ur, up = u[:s], u[s:]
    W[:s, block["self"]] += table[block["rootrel"]] @ ur
    cross = np.where(block["member"], aadj, anon)
    for i in range(f):
        key = block["one"][i]
        W[:s, key] += cross[:, i] * up[i]
        W[s + i, key] += cross[:, i] @ ur + aeq * up[i]
    coef = np.where(block["rels"] == 1, aadj, anon)
    np.add.at(W, (s + block["rows"], block["ids"]), coef * up[block["cols"]])
    off = block["rows"] != block["cols"]
    np.add.at(W, (s + block["cols"][off], block["ids"][off]), coef[off] * up[block["rows"][off]])
    return W


def reduce_faces(keys, C, B, aut, blocks, kers, mag, rounds, tol, zero_tol, log=True, eq=None, skip=None):
    from scipy.sparse import diags
    d = B.shape[1]
    nk = len(keys)
    set_scales(blocks, aut * mag)
    scale = np.asarray(mag, dtype=float)
    if d == 0:
        if (C < 0).any():
            return "infeasible", 0, 0
        found, worst = violations(blocks, kers, aut * C, tol, 3)
        if log:
            print("all counts are determined; smallest scaled eigenvalue", "%.3e" % worst, flush=True)
        return ("infeasible" if found else "feasible"), 0, len(found)
    G = (diags(1.0 / scale) @ B).tocsr()
    h = C / scale
    BT = B.T.tocsr()
    eq_rows, eq_rhs = [], []
    cut_rows, cut_rhs, meta = [], [], []
    fixed = np.zeros(nk, dtype=bool)
    if eq is not None:
        dense = np.asarray(eq[0].todense())
        for r in range(dense.shape[0]):
            eq_rows.append(dense[r])
            eq_rhs.append(float(eq[1][r]))
    if skip is not None:
        fixed[skip] = True
    fixed[np.diff(B.indptr) == 0] = True
    if (C[np.diff(B.indptr) == 0] < 0).any():
        return "infeasible", 0, 0
    t0 = time.time()
    def lp(obj):
        rows = [-G[~fixed]]
        rhs = [h[~fixed]]
        if cut_rows:
            rows.append(-csr_matrix(np.array(cut_rows)))
            rhs.append(np.array(cut_rhs))
        Aeq = csr_matrix(np.array(eq_rows)) if eq_rows else None
        beq = np.array(eq_rhs) if eq_rows else None
        return linprog(obj, A_ub=vstack(rows).tocsr(), b_ub=np.concatenate(rhs), A_eq=Aeq, b_eq=beq, bounds=(None, None), method=STATE.get("lp_method", "highs"))
    def add_eq(row, const):
        norm = max(abs(const), float(np.abs(row).max()), 1e-300)
        if float(np.abs(row).max()) < 1e-12 and abs(const) < 1e-12:
            return
        eq_rows.append(row / norm)
        eq_rhs.append(-const / norm)
    for it in range(rounds):
        free_idx = np.where(~fixed)[0]
        nf = len(free_idx)
        nc = len(cut_rows)
        rows = [hstack([-G[free_idx], identity(nf, format="csr"), csr_matrix((nf, nc))])]
        rhs = [h[free_idx]]
        if nc:
            rows.append(hstack([-csr_matrix(np.array(cut_rows)), csr_matrix((nc, nf)), identity(nc, format="csr")]))
            rhs.append(np.array(cut_rhs))
        Aeq = hstack([csr_matrix(np.array(eq_rows)), csr_matrix((len(eq_rows), nf + nc))]).tocsr() if eq_rows else None
        beq = np.array(eq_rhs) if eq_rows else None
        obj = np.concatenate([np.zeros(d), -np.ones(nf + nc)])
        res = linprog(obj, A_ub=vstack(rows).tocsr(), b_ub=np.concatenate(rhs), A_eq=Aeq, b_eq=beq,
                      bounds=[(None, None)] * d + [(0.0, 1.0)] * (nf + nc), method=STATE.get("lp_method", "highs"))
        if res.status != 0:
            if log:
                print("round", it, "status", res.status, res.message[:60], "equalities", len(eq_rows), "cuts", nc, "time", round(time.time() - t0, 1), flush=True)
            return ("infeasible" if res.status == 2 else "unknown"), len(eq_rows), nc
        y = res.x[:d]
        sl = res.x[d:]
        changed = 0
        for j in [j for j in range(nf) if sl[j] < 1e-6]:
            i = free_idx[j]
            row = np.asarray(G[i].todense()).ravel()
            r2 = lp(-row)
            if r2.status == 0 and h[i] + row @ r2.x <= zero_tol:
                fixed[i] = True
                add_eq(row, h[i])
                changed += 1
        dropped = []
        for j in [j for j in range(nc) if sl[nf + j] < 1e-6]:
            row = np.array(cut_rows[j])
            r2 = lp(-row)
            if r2.status == 0 and cut_rhs[j] + row @ r2.x <= zero_tol:
                b_id, spec, u = meta[j]
                W = row_weights(blocks[b_id], spec, u, nk) * aut[None, :]
                consts = W @ C
                lin = (BT @ W.T).T
                for r in range(W.shape[0]):
                    add_eq(np.asarray(lin[r]).ravel(), float(consts[r]))
                dropped.append(j)
                changed += 1
        for j in sorted(dropped, reverse=True):
            del cut_rows[j]
            del cut_rhs[j]
            del meta[j]
        if changed:
            if log:
                print("round", it, "forced to vanish:", changed, "counts fixed", int(fixed.sum()), "equalities", len(eq_rows), "cuts", len(cut_rows),
                      "time", round(time.time() - t0, 1), flush=True)
            continue
        n = C + B @ y
        found, worst = violations(blocks, kers, aut * n, tol, 3)
        for val, b_id, alpha, u in found:
            w = weights(blocks[b_id], alpha, u, nk) * aut
            row = np.asarray(BT @ w).ravel()
            const = float(w @ C)
            norm = max(abs(const), float(np.abs(row).max()), 1e-300)
            cut_rows.append(row / norm)
            cut_rhs.append(const / norm)
            meta.append((b_id, alpha, u))
        if log:
            print("round", it, "smallest scaled eigenvalue", "%.3e" % worst, "cuts added", len(found), "equalities", len(eq_rows),
                  "counts fixed", int(fixed.sum()), "time", round(time.time() - t0, 1), flush=True)
        if not found:
            rank = np.linalg.matrix_rank(np.array(eq_rows)) if eq_rows else 0
            return "feasible", d - rank, len(cut_rows)
    return "unknown", len(eq_rows), len(cut_rows)


def cmd_involution(args):
    oc, levels, ext, keys, index, cores, C, B = orbit_setup(args.v, args.k, args.orbits)
    kers = kernels(args.v, args.k, 1, 2)
    if args.only:
        kers = [kk for kk in kers if kk[0] in args.only.split(",")]
    t0 = time.time()
    blocks = []
    for s in [int(x) for x in args.types.split(",")]:
        blocks += orbit_blocks(oc, levels, ext, index, s)
    print("types", len(blocks), "largest block", max(b["s"] + b["f"] for b in blocks), "entries", sum(len(b["ids"]) for b in blocks),
          "time", round(time.time() - t0, 1), flush=True)
    aut = np.ones(len(keys))
    if args.census:
        adj = sc.rook()
        sig = {x: (3 * ((-(x // 3)) % 3) + (-(x % 3)) % 3) for x in range(9)}
        moving = [x for x in range(9) if sig[x] != x]
        fixed = [x for x in range(9) if sig[x] == x][0]
        mult = np.zeros(len(keys))
        def rec2(chosen, m):
            verts = [fixed]
            for x in chosen:
                verts += [x, sig[x]]
            pos = {x: i for i, x in enumerate(verts)}
            edges = tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a in verts for b in adj[a] if b in pos and pos[a] < pos[b]))
            ck, _ = oc.orbit_canon(m, list(edges))
            if (m, edges) == ck:
                mult[index[ck]] += 1
            if m == args.orbits:
                return
            used = set(verts)
            for x in moving:
                if x not in used:
                    rec2(chosen + [x], m + 1)
        rec2([], 0)
        y = np.array([mult[index[key]] for key in cores])
        print("census of the rook graph: largest deviation from the identities", np.abs(C + B @ y - mult).max())
        set_scales(blocks, np.maximum(mult, 1e-3))
        found, worst = violations(blocks, kers, mult, 1e-9, 3)
        print("smallest scaled eigenvalue at the true counts", "%.3e" % worst, "violations", len(found))
        return
    ref = orbit_reference(oc, keys, args.v, args.k)
    if args.ipm:
        STATE["lp_method"] = "highs-ipm"
    if args.reduce:
        status, a, b = reduce_faces(keys, C, B, aut, blocks, kers, ref, args.rounds, args.tol, 1e-9)
        print("verdict:", status, "; dimension of the remaining face" if status == "feasible" else "; equalities", a, "; cuts", b)
        return
    if args.sdp:
        t1 = time.time()
        status, tval, total = solve_sdp(keys, C, B, aut, blocks, kers, ref)
        print("semidefinite programme: status", status, "largest common lower bound for the scaled eigenvalues", tval,
              "total matrix size", total, "time", round(time.time() - t1, 1), flush=True)
        return
    status, point, cuts = solve(keys, C, B, aut, blocks, kers, args.v, args.k, args.rounds, args.tol, args.per_block, mag=ref)
    print("verdict:", status, "with", len(cuts), "cuts")
    if status == "infeasible" and "certificate" in STATE:
        cert = STATE["certificate"]
        names = {alpha: name for name, alpha in kers}
        act = [(m, i) for i, m in enumerate(cert["cut_dual"]) if m > 1e-9]
        rows_act = [(m, i) for i, m in enumerate(cert["row_dual"]) if m > 1e-9]
        print("cuts with a positive multiplier:", len(act), "counts with a positive multiplier:", len(rows_act))
        for m, i in sorted(act, reverse=True)[:20]:
            b_id, alpha, u, norm = cert["cut_info"][i]
            key = keys[blocks[b_id]["self"]]
            print("  type with", key[0], "orbits and edges", key[1], "kernel", names[alpha], "weight", round(m, 6))


def named_graph(name):
    if name == "rook":
        return sc.rook(), (9, 4, 1, 2)
    if name == "gq22":
        pts = list(itertools.combinations(range(6), 2))
        adj = {i: set(j for j in range(15) if not set(pts[i]) & set(pts[j])) for i in range(15)}
        return adj, (15, 6, 1, 3)
    if name == "gq24":
        names = [("a", i) for i in range(6)] + [("b", i) for i in range(6)] + [("c", p) for p in itertools.combinations(range(6), 2)]
        def meet(x, y):
            if x[0] == "a" and y[0] == "b":
                return x[1] != y[1]
            if x[0] == "b" and y[0] == "a":
                return x[1] != y[1]
            if x[0] in "ab" and y[0] == "c":
                return x[1] in y[1]
            if x[0] == "c" and y[0] in "ab":
                return y[1] in x[1]
            if x[0] == "c" and y[0] == "c":
                return not set(x[1]) & set(y[1])
            return False
        adj = {i: set(j for j in range(27) if j != i and meet(names[i], names[j])) for i in range(27)}
        return adj, (27, 10, 1, 5)
    if name == "rook4":
        adj = {4 * a + b: set(4 * c + e for c in range(4) for e in range(4) if (a == c) != (b == e)) for a in range(4) for b in range(4)}
        return adj, (16, 6, 2, 2)
    if name == "rook4c":
        adj = {4 * a + b: set(4 * c + e for c in range(4) for e in range(4) if a != c and b != e) for a in range(4) for b in range(4)}
        return adj, (16, 9, 4, 6)
    if name == "triangular7":
        pts = list(itertools.combinations(range(7), 2))
        adj = {i: set(j for j in range(21) if j != i and set(pts[i]) & set(pts[j])) for i in range(21)}
        return adj, (21, 10, 5, 6)
    if name == "kneser7":
        pts = list(itertools.combinations(range(7), 2))
        adj = {i: set(j for j in range(21) if not set(pts[i]) & set(pts[j])) for i in range(21)}
        return adj, (21, 10, 3, 6)
    if name == "schlafli":
        base, _ = named_graph("gq24")
        adj = {i: set(j for j in range(27) if j != i and j not in base[i]) for i in range(27)}
        return adj, (27, 16, 10, 8)
    if name == "petersenc":
        pts = list(itertools.combinations(range(5), 2))
        adj = {i: set(j for j in range(10) if j != i and set(pts[i]) & set(pts[j])) for i in range(10)}
        return adj, (10, 6, 3, 4)
    raise ValueError(name)


def cmd_verify(args):
    adj, (v, k, lam, mu) = named_graph(args.graph)
    for a in adj:
        if len(adj[a]) != k:
            raise RuntimeError("degree")
        for b in adj:
            if a < b and len(adj[a] & adj[b]) != (lam if b in adj[a] else mu):
                raise RuntimeError("common neighbours")
    levels, keys, index, cores, C, B, aut = setup(v, k, lam, mu, args.levels)
    t0 = time.time()
    counts = sc.brute_counts(adj, args.levels)
    n = np.zeros(len(keys))
    for key, c in counts.items():
        n[index[key]] = c
    y = np.array([n[index[key]] / STATE["nat"][index[key]] for key in cores])
    err = np.abs(C + B @ y - n).max()
    print("census of", args.graph, "done in", round(time.time() - t0, 1), "largest deviation from the identities", err, flush=True)
    kers = kernels(v, k, lam, mu)
    for s in range(1, args.levels - 1):
        blocks = build_blocks(levels, index, k, s, args.procs)
        mag = STATE["nat"]
        set_scales(blocks, aut * mag)
        found, worst = violations(blocks, kers, aut * n, 1e-9, 3)
        ranks = []
        for block in blocks[:3]:
            for name, alpha in kers:
                M = assemble(block, alpha, aut * n)
                ev = np.linalg.eigvalsh(M)
                ranks.append((block["s"] + block["f"], int((ev > 1e-9 * max(ev.max(), 1e-300)).sum())))
        print("  types on", s, "vertices: smallest scaled eigenvalue", "%.3e" % worst, "violations", len(found), "sizes and ranks of the first blocks", ranks, flush=True)
    for s in range(1, args.levels - 3):
        blocks = build_blocks(levels, index, k, s, args.procs, pairs=True)
        set_scales(blocks, aut * mag)
        found, worst = violations(blocks, kers, aut * n, 1e-9, 3)
        print("  pair types on", s, "vertices: smallest scaled eigenvalue", "%.3e" % worst, "violations", len(found), flush=True)


def has_prism(key):
    n, edges = key[0], key[1]
    adj = sc.adjacency(n, edges)
    tris = [t for t in itertools.combinations(range(n), 3)
            if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
    for i in range(len(tris)):
        for j in range(i + 1, len(tris)):
            if not set(tris[i]) & set(tris[j]) and sc.is_prism(adj, tris[i], tris[j]):
                return True
    return False


def cmd_feasible(args):
    levels, keys, index, cores, C, B, aut = setup(args.v, args.k, args.lam, args.mu, args.levels)
    kers = kernels(args.v, args.k, args.lam, args.mu)
    if args.only:
        kers = [kk for kk in kers if kk[0] in args.only.split(",")]
    print("kernels", kers, flush=True)
    blocks = []
    for s in [int(x) for x in args.types.split(",") if x]:
        blocks += build_blocks(levels, index, args.k, s, args.procs)
    for s in [int(x) for x in args.pairs.split(",") if x]:
        blocks += build_blocks(levels, index, args.k, s, args.procs, pairs=True)
    eq = None
    skip = None
    if args.forbid == "prism":
        skip = np.array([i for i, key in enumerate(keys) if has_prism(key)], dtype=np.int64)
        eq = (B[skip], -C[skip])
        print("configurations that contain a prism and are required to be absent:", len(skip), flush=True)
    if args.ipm:
        STATE["lp_method"] = "highs-ipm"
    if args.reduce:
        status, a, b = reduce_faces(keys, C, B, aut, blocks, kers, STATE["nat"], args.rounds, args.tol, 1e-9, eq=eq, skip=skip)
        print("verdict:", status, "; dimension of the remaining face" if status == "feasible" else "; equalities", a, "; cuts", b)
        return
    status, point, cuts = solve(keys, C, B, aut, blocks, kers, args.v, args.k, args.rounds, args.tol, args.per_block,
                                eq=eq, skip=skip, mag=STATE["nat"], row_scale=STATE["nat"])
    print("verdict:", status, "with", len(cuts), "cuts")
    if status == "infeasible" and "certificate" in STATE:
        cert = STATE["certificate"]
        names = {alpha: name for name, alpha in kers}
        act = [(m, i) for i, m in enumerate(cert["cut_dual"]) if m > 1e-9]
        rows_act = [(m, i) for i, m in enumerate(cert["row_dual"]) if m > 1e-9]
        print("cuts with a positive multiplier:", len(act), "counts with a positive multiplier:", len(rows_act))
        by = {}
        for m, i in act:
            b_id, alpha, u, norm = cert["cut_info"][i]
            block = blocks[b_id]
            key = keys[block["self"]]
            label = names[alpha] if alpha in names else " x ".join(names[a] for a in alpha)
            by.setdefault((key, block.get("kind", "single") + " " + label), []).append(m)
        for (key, name), ms in sorted(by.items(), key=lambda z: -sum(z[1])):
            print("  type with", key[0], "vertices and edges", key[1], "kernel", name, "cuts", len(ms), "weight", round(sum(ms), 6))
        for m, i in sorted(rows_act, reverse=True)[:40]:
            key = keys[cert["use"][i]]
            print("  count of the graph with", key[0], "vertices and edges", key[1], "multiplier", round(m, 6))
    if args.prisms and status == "feasible" and (args.lam, args.mu) == (1, 2):
        pi = index[sc.prism_key()]
        row = np.asarray(B[pi].todense()).ravel()
        for name, sense in (("largest", -1.0), ("smallest", 1.0)):
            st, pt, _ = solve(keys, C, B, aut, blocks, kers, args.v, args.k, args.rounds, args.tol, args.per_block,
                              objective=(C[pi], row), sense=sense, quiet=True, mag=STATE["nat"], row_scale=STATE["nat"])
            print(name, "number of prisms:", st, None if pt is None else pt[1], flush=True)


def exact_weights(block, alpha, u):
    from fractions import Fraction
    s, f = block["s"], block["f"]
    aeq, aadj, anon = alpha
    table = [aeq, aadj, anon]
    w = {}
    def add(key, val):
        if val != 0:
            w[key] = w.get(key, Fraction(0)) + val
    tot = Fraction(0)
    for a in range(s):
        for b in range(s):
            tot += u[a] * u[b] * table[int(block["rootrel"][a, b])]
    add(int(block["self"]), tot)
    for i in range(f):
        up = u[s + i]
        if up == 0:
            continue
        cr = Fraction(0)
        for a in range(s):
            cr += u[a] * (aadj if block["member"][a, i] else anon)
        add(int(block["one"][i]), 2 * cr * up + aeq * up * up)
    for r, c, idx, rel in zip(block["rows"], block["cols"], block["ids"], block["rels"]):
        val = (aadj if rel == 1 else anon) * u[s + int(r)] * u[s + int(c)]
        if r != c:
            val = 2 * val
        add(int(idx), val)
    return w


def exact_solve(columns, target):
    from fractions import Fraction
    m = len(target)
    n = len(columns)
    rows = [[columns[j][i] for j in range(n)] + [target[i]] for i in range(m)]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [x - fac * y for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    for i in range(r, m):
        if rows[i][n] != 0:
            return None, "inconsistent"
    if len(piv) < n:
        return None, "not unique"
    return [rows[i][n] for i in range(n)], "unique"


def cmd_certify(args):
    from fractions import Fraction
    v, k, lam, mu = args.v, args.k, args.lam, args.mu
    sc.LAM, sc.MU = lam, mu
    levels = sc.enumerate_levels(args.levels, k)
    value, cores, constraints = sc.triangular(levels, v, k, 0, 1)
    keys = list(value.keys())
    index = {key: i for i, key in enumerate(keys)}
    d = len(cores)
    print("extra equations among the free counts:", len(constraints), flush=True)
    C = np.array([float(value[key][0]) for key in keys])
    Bd = np.zeros((len(keys), d))
    for i, key in enumerate(keys):
        for j, a in value[key][1].items():
            Bd[i, j] = float(a)
    B = csr_matrix(Bd)
    auti = [igraph.Graph(n=key[0], edges=list(key[1])).count_automorphisms() for key in keys]
    aut = np.array(auti, dtype=float)
    kers = kernels(v, k, lam, mu)
    names = {alpha: name for name, alpha in kers}
    blocks = []
    for s in [int(x) for x in args.types.split(",")]:
        blocks += build_blocks(levels, index, k, s, args.procs)
    status, point, cuts = solve(keys, C, B, aut, blocks, kers, v, k, args.rounds, args.tol, args.per_block)
    if status != "infeasible":
        print("no certificate: the float programme is", status)
        return
    cert = STATE["certificate"]
    chosen = [i for i, m in enumerate(cert["cut_dual"]) if m > 1e-9]
    exact_cuts = []
    for i in chosen:
        b_id, alpha, u, norm = cert["cut_info"][i]
        block = blocks[b_id]
        dg = block["scale"]
        vs = u * dg
        vs = vs / np.abs(vs).max()
        ue = [Fraction(int(round(x * args.digits)), args.digits) / Fraction(float(g)) for x, g in zip(vs, dg)]
        w = exact_weights(block, alpha, ue)
        const = Fraction(0)
        vec = {}
        for idx, val in w.items():
            c0, v0 = value[keys[idx]]
            const += val * auti[idx] * c0
            for j, a in v0.items():
                vec[j] = vec.get(j, Fraction(0)) + val * auti[idx] * a
        exact_cuts.append((b_id, alpha, ue, const, vec))
    G, h, free, mag = lp_rows(keys, C, B, v, k)
    use = np.where(free > 0)[0]
    A = hstack([-G[use], csr_matrix(np.ones((len(use), 1)))]).tocsr()
    b = h[use].copy()
    rows_f = []
    rhs_f = []
    for b_id, alpha, ue, const, vec in exact_cuts:
        row = np.zeros(d)
        for j, a in vec.items():
            row[j] = float(a)
        norm = max(abs(float(const)), np.abs(row).max())
        rows_f.append(row / norm)
        rhs_f.append(float(const) / norm)
    A = vstack([A, hstack([-csr_matrix(np.array(rows_f)), csr_matrix((len(rows_f), 1))])]).tocsr()
    b = np.concatenate([b, np.array(rhs_f)])
    obj = np.zeros(d + 1)
    obj[d] = -1.0
    res = linprog(obj, A_ub=A, b_ub=b, bounds=[(None, None)] * d + [(None, 1.0)], method="highs")
    print("float programme with the rounded cuts: status", res.status, "slack", res.x[d] if res.status == 0 else None, flush=True)
    if res.status != 0 or res.x[d] > -1e-7:
        print("the rounded cuts do not give a contradiction")
        return
    dual = -res.ineqlin.marginals
    sup_rows = [int(use[i]) for i in range(len(use)) if dual[i] > 1e-10]
    sup_cuts = [i for i in range(len(exact_cuts)) if dual[len(use) + i] > 1e-10]
    print("support:", len(sup_rows), "counts and", len(sup_cuts), "cuts", flush=True)
    columns = []
    consts = []
    for r in sup_rows:
        c0, v0 = value[keys[r]]
        columns.append([v0.get(j, Fraction(0)) for j in range(d)] + [Fraction(1)])
        consts.append(c0)
    for i in sup_cuts:
        b_id, alpha, ue, const, vec = exact_cuts[i]
        columns.append([vec.get(j, Fraction(0)) for j in range(d)] + [Fraction(0)])
        consts.append(const)
    target = [Fraction(0)] * d + [Fraction(1)]
    sol, how = exact_solve(columns, target)
    print("exact solution of the multiplier equations:", how, flush=True)
    if sol is None:
        return
    total = sum(m * c for m, c in zip(sol, consts))
    ok = all(m >= 0 for m in sol)
    print("all multipliers non-negative:", ok)
    print("value of the combination, which is identically constant:", total, "=", float(total))
    print("CONTRADICTION VERIFIED IN EXACT ARITHMETIC" if ok and total < 0 else "not verified")
    for m, r in zip(sol[:len(sup_rows)], sup_rows):
        key = keys[r]
        print("  count:", key[0], "vertices, edges", key[1], "multiplier", m)
    for m, i in zip(sol[len(sup_rows):], sup_cuts):
        b_id, alpha, ue, const, vec = exact_cuts[i]
        block = blocks[b_id]
        key = keys[block["self"]]
        print("  cut: type", key[0], "vertices, edges", key[1], "kernel", names[alpha], alpha, "multiplier", m)
        dg = block["scale"]
        big = max(abs(float(x) * g) for x, g in zip(ue, dg))
        print("   vector in scaled coordinates (root or neighbours among the roots, value):")
        for j, x in enumerate(ue):
            val = float(x) * dg[j] / big
            if abs(val) > 5e-4:
                label = "root %d" % j if j < block["s"] else "pattern " + str(block["pats"][j - block["s"]])
                print("     ", label, round(val, 3))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    ve = sub.add_parser("verify")
    ve.add_argument("--graph", default="gq22")
    ve.add_argument("--levels", type=int, default=7)
    ve.add_argument("--procs", type=int, default=6)
    ve.set_defaults(fn=cmd_verify)
    fe = sub.add_parser("feasible")
    fe.add_argument("--v", type=int, default=99)
    fe.add_argument("--k", type=int, default=14)
    fe.add_argument("--lam", type=int, default=1)
    fe.add_argument("--mu", type=int, default=2)
    fe.add_argument("--levels", type=int, default=9)
    fe.add_argument("--types", default="7")
    fe.add_argument("--pairs", default="")
    fe.add_argument("--only", default="")
    fe.add_argument("--rounds", type=int, default=200)
    fe.add_argument("--tol", type=float, default=1e-6)
    fe.add_argument("--per-block", dest="per_block", type=int, default=3)
    fe.add_argument("--procs", type=int, default=6)
    fe.add_argument("--prisms", action="store_true")
    fe.add_argument("--forbid", default="")
    fe.add_argument("--reduce", action="store_true")
    fe.add_argument("--ipm", action="store_true")
    fe.set_defaults(fn=cmd_feasible)
    iv = sub.add_parser("involution")
    iv.add_argument("--v", type=int, default=99)
    iv.add_argument("--k", type=int, default=14)
    iv.add_argument("--orbits", type=int, default=5)
    iv.add_argument("--types", default="3")
    iv.add_argument("--only", default="")
    iv.add_argument("--rounds", type=int, default=200)
    iv.add_argument("--tol", type=float, default=1e-6)
    iv.add_argument("--per-block", dest="per_block", type=int, default=3)
    iv.add_argument("--census", action="store_true")
    iv.add_argument("--sdp", action="store_true")
    iv.add_argument("--reduce", action="store_true")
    iv.add_argument("--ipm", action="store_true")
    iv.set_defaults(fn=cmd_involution)
    ce = sub.add_parser("certify")
    ce.add_argument("--v", type=int, default=57)
    ce.add_argument("--k", type=int, default=14)
    ce.add_argument("--lam", type=int, default=1)
    ce.add_argument("--mu", type=int, default=4)
    ce.add_argument("--levels", type=int, default=8)
    ce.add_argument("--types", default="6")
    ce.add_argument("--rounds", type=int, default=200)
    ce.add_argument("--tol", type=float, default=1e-6)
    ce.add_argument("--per-block", dest="per_block", type=int, default=3)
    ce.add_argument("--procs", type=int, default=6)
    ce.add_argument("--digits", type=int, default=10000)
    ce.set_defaults(fn=cmd_certify)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
