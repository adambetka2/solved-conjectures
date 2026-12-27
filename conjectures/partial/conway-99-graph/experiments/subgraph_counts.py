import argparse
import itertools
import sys
import time

import igraph
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


LAM = 1
MU = 2


def canon(n, edges, colors=None):
    g = igraph.Graph(n=n, edges=list(edges))
    if colors is None:
        perm = g.canonical_permutation()
    else:
        perm = g.canonical_permutation(color=colors)
    inv = [0] * n
    for i, p in enumerate(perm):
        inv[p] = i
    new_edges = tuple(sorted(tuple(sorted((inv[a], inv[b]))) for a, b in edges))
    if colors is None:
        return (n, new_edges)
    new_colors = [0] * n
    for i in range(n):
        new_colors[inv[i]] = colors[i]
    return (n, new_edges, tuple(new_colors))


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def admissible_extension(adj, nbrs):
    nset = set(nbrs)
    n = len(adj)
    for a in range(n):
        ca = len(adj[a] & nset)
        if a in nset:
            if ca > LAM:
                return False
        else:
            if ca > MU:
                return False
    lst = sorted(nset)
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            a, b = lst[i], lst[j]
            c = len(adj[a] & adj[b]) + 1
            if b in adj[a]:
                if c > LAM:
                    return False
            else:
                if c > MU:
                    return False
    return True


def enumerate_levels(nmax, kmax):
    levels = [{(0, ()): None}]
    for n in range(nmax):
        cur = {}
        for key in levels[n]:
            edges = key[1]
            adj = adjacency(n, edges)
            for mask in range(1 << n):
                nbrs = [i for i in range(n) if (mask >> i) & 1]
                if len(nbrs) > kmax:
                    continue
                if any(len(adj[a]) + 1 > kmax for a in nbrs):
                    continue
                if not admissible_extension(adj, nbrs):
                    continue
                new_edges = list(edges) + [(a, n) for a in nbrs]
                ckey = canon(n + 1, new_edges)
                if ckey not in cur:
                    cur[ckey] = None
        levels.append(cur)
    return levels


def target(v, k, n, adj, subset):
    if len(subset) == 0:
        return v - n
    if len(subset) == 1:
        (a,) = subset
        return k - len(adj[a])
    a, b = subset
    cn = len(adj[a] & adj[b])
    return (LAM if b in adj[a] else MU) - cn


def build_system(levels, v, k):
    index = {}
    for lev in levels:
        for key in lev:
            index[key] = len(index)
    rows, cols, vals = [], [], []
    rhs = []
    eq_index = {}
    def eq_row(tag):
        if tag not in eq_index:
            eq_index[tag] = len(eq_index)
            rhs.append(0.0)
        return eq_index[tag]
    entries = {}
    def add(r, c, val):
        entries[(r, c)] = entries.get((r, c), 0) + val
    r0 = eq_row("unit")
    add(r0, index[(0, ())], 1)
    rhs[r0] = 1.0
    for n in range(len(levels) - 1):
        for key in levels[n]:
            edges = key[1]
            adj = adjacency(n, edges)
            subsets = [()] + [(a,) for a in range(n)] + list(itertools.combinations(range(n), 2))
            mult = {}
            tval = {}
            for sub in subsets:
                colors = [1 if i in sub else 0 for i in range(n)]
                ck = canon(n, edges, colors)
                mult[ck] = mult.get(ck, 0) + 1
                tval[ck] = target(v, k, n, adj, sub)
            for ck, m in mult.items():
                r = eq_row(ck)
                add(r, index[key], -m * tval[ck])
        for key in levels[n + 1]:
            edges = key[1]
            adj = adjacency(n + 1, edges)
            col = index[key]
            for x in range(n + 1):
                rest = [i for i in range(n + 1) if i != x]
                pos = {old: new for new, old in enumerate(rest)}
                sub_edges = [(pos[a], pos[b]) for a, b in edges if a != x and b != x]
                nb = sorted(pos[a] for a in adj[x])
                subsets = [()] + [(a,) for a in nb] + list(itertools.combinations(nb, 2))
                for sub in subsets:
                    colors = [1 if i in sub else 0 for i in range(n)]
                    ck = canon(n, sub_edges, colors)
                    if ck not in eq_index:
                        raise RuntimeError("missing equation key")
                    add(eq_index[ck], col, 1)
    return index, entries, rhs, len(eq_index)


def float_system(index, entries, rhs, neq):
    rows, cols, vals = [], [], []
    for (r, c), val in entries.items():
        rows.append(r)
        cols.append(c)
        vals.append(float(val))
    A = coo_matrix((vals, (rows, cols)), shape=(neq, len(index))).tocsr()
    return A, np.array(rhs)


def exact_parametrization(index, entries, rhs, neq):
    import flint
    nvar = len(index)
    M = flint.fmpq_mat(neq, nvar + 1)
    for (r, c), val in entries.items():
        M[r, c] = flint.fmpq(int(val))
    for r in range(neq):
        if rhs[r]:
            M[r, nvar] = flint.fmpq(int(rhs[r]))
    R, rank = M.rref()
    pivots = []
    r = 0
    for c in range(nvar + 1):
        if r < rank and R[r, c] != 0:
            pivots.append(c)
            r += 1
    if nvar in pivots:
        return None
    free = [c for c in range(nvar) if c not in pivots]
    x0 = [flint.fmpq(0)] * nvar
    for i, c in enumerate(pivots):
        x0[c] = R[i, nvar]
    basis = []
    for f in free:
        vec = [flint.fmpq(0)] * nvar
        vec[f] = flint.fmpq(1)
        for i, c in enumerate(pivots):
            vec[c] = -R[i, f]
        basis.append(vec)
    return x0, basis, free


def magnitude(key, v, k):
    n, edges = key[0], key[1]
    if n == 0:
        return 1.0
    adj = adjacency(n, edges)
    seen = []
    est = 1.0
    remaining = set(range(n))
    while remaining:
        best = max(remaining, key=lambda x: (len(adj[x] & set(seen)), len(adj[x])))
        c = len(adj[best] & set(seen))
        if c == 0:
            est *= v
        elif c == 1:
            est *= k
        elif c == 2:
            est *= 1.5
        else:
            est *= 0.2
        seen.append(best)
        remaining.discard(best)
    aut = igraph.Graph(n=n, edges=list(edges)).count_automorphisms()
    return max(est / aut, 1.0)


def cmd_float(args):
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    print("level sizes", [len(l) for l in levels], "time", round(time.time() - t0, 1), flush=True)
    index, entries, rhs, neq = build_system(levels, args.v, args.k)
    print("variables", len(index), "equations", neq, "time", round(time.time() - t0, 1), flush=True)
    nvar = len(index)
    scale = np.ones(nvar)
    for key, i in index.items():
        scale[i] = magnitude(key, args.v, args.k)
    rows, cols, vals = [], [], []
    for (r, c), val in entries.items():
        rows.append(r)
        cols.append(c)
        vals.append(float(val) * scale[c])
    A = coo_matrix((vals, (rows, cols)), shape=(neq, nvar)).tocsr()
    b = np.array(rhs, dtype=float)
    rownorm = np.maximum(np.abs(A).max(axis=1).toarray().ravel(), 1e-300)
    from scipy.sparse import diags
    A = diags(1.0 / rownorm) @ A
    b = b / rownorm
    ti = index[prism_key()]
    c = np.zeros(nvar)
    c[ti] = 1.0
    opts = {"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9}
    lo = linprog(c, A_eq=A, b_eq=b, bounds=(0, None), method="highs", options=opts)
    hi = linprog(-c, A_eq=A, b_eq=b, bounds=(0, None), method="highs", options=opts)
    print("status", lo.status, hi.status, "time", round(time.time() - t0, 1))
    if lo.status == 0 and hi.status == 0:
        print("prism range", lo.fun * scale[ti], -hi.fun * scale[ti])


def degree_sequence(key):
    n, edges = key[0], key[1]
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    return tuple(sorted(deg))


def triangles(key):
    n, edges = key[0], key[1]
    adj = adjacency(n, edges)
    return sum(1 for a, b, c in itertools.combinations(range(n), 3)
               if b in adj[a] and c in adj[a] and c in adj[b])


def prism_key():
    edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    return canon(6, edges)


def brute_counts(adj, nmax):
    verts = sorted(adj)
    counts = {}
    for n in range(nmax + 1):
        for sub in itertools.combinations(verts, n):
            pos = {x: i for i, x in enumerate(sub)}
            edges = [(pos[a], pos[b]) for a in sub for b in adj[a] if b in pos and pos[a] < pos[b]]
            ck = canon(n, edges)
            counts[ck] = counts.get(ck, 0) + 1
    return counts


def rook():
    adj = {}
    for a in range(3):
        for b in range(3):
            adj[3 * a + b] = set(3 * c + d for c in range(3) for d in range(3)
                                 if (a == c) != (b == d))
    return adj


def cmd_control(args):
    levels = enumerate_levels(args.levels, 4)
    index, entries, rhs, neq = build_system(levels, 9, 4)
    A, b = float_system(index, entries, rhs, neq)
    counts = brute_counts(rook(), args.levels)
    x = np.zeros(len(index))
    for key, val in counts.items():
        if key not in index:
            print("brute force found inadmissible graph", key)
            return
        x[index[key]] = val
    resid = A @ x - b
    print("variables", len(index), "equations", A.shape[0], "max residual", float(np.abs(resid).max()))


def reduced_lp(x0, basis, objective_index, sense):
    d = len(basis)
    nvar = len(x0)
    G = np.zeros((nvar, d))
    h = np.zeros(nvar)
    for i in range(nvar):
        row = [float(basis[j][i]) for j in range(d)]
        scale = max([abs(float(x0[i]))] + [abs(r) for r in row] + [1e-300])
        for j in range(d):
            G[i, j] = -row[j] / scale
        h[i] = float(x0[i]) / scale
    c = np.array([float(basis[j][objective_index]) for j in range(d)])
    cs = np.abs(c).max() if np.abs(c).max() > 0 else 1.0
    res = linprog(sense * c / cs, A_ub=G, b_ub=h, bounds=(None, None), method="highs")
    return res


def certificate(x0, basis, inv, objective_index, res, sense):
    import flint
    d = len(basis)
    marg = res.ineqlin.marginals
    order = sorted(range(len(x0)), key=lambda i: marg[i])
    tight = [i for i in order if abs(marg[i]) > 1e-9 and i != objective_index][: 4 * d]
    for size in sorted(set([len(tight)] + list(range(1, len(tight) + 1))), key=lambda z: (z != len(tight), z)):
        sel = tight[:size]
        M = flint.fmpq_mat(d, size + 1)
        for j in range(d):
            for c, i in enumerate(sel):
                M[j, c] = basis[j][i]
            M[j, size] = -basis[j][objective_index]
        R, rank = M.rref()
        piv = []
        r = 0
        for c in range(size + 1):
            if r < rank and R[r, c] != 0:
                piv.append(c)
                r += 1
        if size in piv:
            continue
        coef = [flint.fmpq(0)] * size
        for r_, c in enumerate(piv):
            coef[c] = R[r_, size]
        if sense > 0:
            ok = all(c <= 0 for c in coef)
        else:
            ok = all(c >= 0 for c in coef)
        if not ok:
            continue
        const = x0[objective_index] + sum((coef[c] * x0[i] for c, i in enumerate(sel)), flint.fmpq(0))
        return const, [(inv[i], coef[c]) for c, i in enumerate(sel) if coef[c] != 0]
    return None


def cmd_range(args):
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    print("level sizes", [len(l) for l in levels], "time", round(time.time() - t0, 1), flush=True)
    index, entries, rhs, neq = build_system(levels, args.v, args.k)
    print("variables", len(index), "equations", neq, "time", round(time.time() - t0, 1), flush=True)
    par = exact_parametrization(index, entries, rhs, neq)
    if par is None:
        print("equations inconsistent over the rationals")
        return
    x0, basis, free = par
    inv = {i: key for key, i in index.items()}
    print("free parameters", len(free), "time", round(time.time() - t0, 1), flush=True)
    per_level = {}
    for f in free:
        per_level[inv[f][0]] = per_level.get(inv[f][0], 0) + 1
    print("free parameters by number of vertices", sorted(per_level.items()), flush=True)
    fixed_negative = [i for i in range(len(x0)) if all(b[i] == 0 for b in basis) and x0[i] < 0]
    for i in fixed_negative:
        key = inv[i]
        print("  forced negative count:", key, x0[i])
    target_key = prism_key() if args.target == "prism" else canon(9, [(3 * a + b, 3 * c + d) for a in range(3) for b in range(3) for c in range(3) for d in range(3) if (a == c) != (b == d) and 3 * a + b < 3 * c + d])
    if target_key not in index:
        print("target not present at this level")
        return
    ti = index[target_key]
    if not basis:
        print("unique solution; target count", x0[ti], "all nonnegative", all(x >= 0 for x in x0))
        return
    lo = reduced_lp(x0, basis, ti, 1.0)
    hi = reduced_lp(x0, basis, ti, -1.0)
    print("reduced LP status", lo.status, hi.status, flush=True)
    if lo.status == 0 and hi.status == 0:
        plo = float(x0[ti]) + sum(float(basis[j][ti]) * lo.x[j] for j in range(len(basis)))
        phi = float(x0[ti]) + sum(float(basis[j][ti]) * hi.x[j] for j in range(len(basis)))
        print("target count range", plo, phi, flush=True)
        for name, res, sense in (("upper", hi, -1.0), ("lower", lo, 1.0)):
            cert = certificate(x0, basis, inv, ti, res, sense)
            if cert is None:
                print(name, "bound: no exact certificate found")
                continue
            const, terms = cert
            print(name, "bound exact:", const, "=", float(const))
            for key, c in terms:
                print("   coefficient", c, "on graph with", key[0], "vertices", len(key[1]), "edges", key[1])


def edge_count(key):
    return len(key[1])


def triangular(levels, v, k, sample, seed):
    import random
    from fractions import Fraction
    rng = random.Random(seed)
    value = {(0, ()): (Fraction(1), {})}
    cores = []
    constraints = []
    t0 = time.time()
    for n in range(len(levels) - 1):
        eqs = {}
        for key in levels[n]:
            edges = key[1]
            adj = adjacency(n, edges)
            subsets = [()] + [(a,) for a in range(n)] + list(itertools.combinations(range(n), 2))
            for sub in subsets:
                colors = [1 if i in sub else 0 for i in range(n)]
                ck = canon(n, edges, colors)
                if ck not in eqs:
                    eqs[ck] = [key, 0, target(v, k, n, adj, sub), {}]
                eqs[ck][1] += 1
        owner = {}
        for key in levels[n + 1]:
            edges = key[1]
            adj = adjacency(n + 1, edges)
            own = []
            for x in range(n + 1):
                rest = [i for i in range(n + 1) if i != x]
                pos = {old: new for new, old in enumerate(rest)}
                sub_edges = [(pos[a], pos[b]) for a, b in edges if a != x and b != x]
                nb = sorted(pos[a] for a in adj[x])
                subsets = [()] + [(a,) for a in nb] + list(itertools.combinations(nb, 2))
                for sub in subsets:
                    colors = [1 if i in sub else 0 for i in range(n)]
                    ck = canon(n, sub_edges, colors)
                    terms = eqs[ck][3]
                    terms[key] = terms.get(key, 0) + 1
                    if len(sub) == len(nb):
                        own.append(ck)
            owner[key] = own
        used = set()
        for key in sorted(levels[n + 1], key=lambda z: -edge_count(z)):
            own = owner[key]
            if not own:
                cores.append(key)
                value[key] = (Fraction(0), {len(cores) - 1: Fraction(1)})
                continue
            ck = own[0]
            used.add(ck)
            base, mult, tv, terms = eqs[ck]
            c0, vec0 = value[base]
            factor = Fraction(mult * tv)
            const = c0 * factor
            vec = {j: a * factor for j, a in vec0.items()}
            for other, m in terms.items():
                if other == key:
                    continue
                c1, vec1 = value[other]
                const -= m * c1
                for j, a in vec1.items():
                    vec[j] = vec.get(j, 0) - m * a
            m0 = terms[key]
            value[key] = (const / m0, {j: a / m0 for j, a in vec.items() if a != 0})
        unused = [ck for ck in eqs if ck not in used]
        if sample and len(unused) > sample:
            unused = rng.sample(unused, sample)
        for ck in unused:
            base, mult, tv, terms = eqs[ck]
            c0, vec0 = value[base]
            factor = Fraction(mult * tv)
            const = -c0 * factor
            vec = {j: -a * factor for j, a in vec0.items()}
            for other, m in terms.items():
                c1, vec1 = value[other]
                const += m * c1
                for j, a in vec1.items():
                    vec[j] = vec.get(j, 0) + m * a
            vec = {j: a for j, a in vec.items() if a != 0}
            if vec or const != 0:
                constraints.append((const, vec))
        print("level", n + 1, "graphs", len(levels[n + 1]), "cores", len(cores), "constraints", len(constraints),
              "time", round(time.time() - t0, 1), flush=True)
    return value, cores, constraints


def solve_cores(cores, constraints):
    import flint
    nc = len(cores)
    if not constraints:
        return [flint.fmpq(0)] * nc, [[flint.fmpq(1) if i == j else flint.fmpq(0) for i in range(nc)] for j in range(nc)]
    M = flint.fmpq_mat(len(constraints), nc + 1)
    for r, (const, vec) in enumerate(constraints):
        for j, a in vec.items():
            M[r, j] = flint.fmpq(a.numerator, a.denominator)
        M[r, nc] = flint.fmpq(-const.numerator, const.denominator)
    R, rank = M.rref()
    pivots = []
    r = 0
    for c in range(nc + 1):
        if r < rank and R[r, c] != 0:
            pivots.append(c)
            r += 1
    if nc in pivots:
        return None
    free = [c for c in range(nc) if c not in pivots]
    c0 = [flint.fmpq(0)] * nc
    for i, c in enumerate(pivots):
        c0[c] = R[i, nc]
    basis = []
    for f in free:
        vec = [flint.fmpq(0)] * nc
        vec[f] = flint.fmpq(1)
        for i, c in enumerate(pivots):
            vec[c] = -R[i, f]
        basis.append(vec)
    return c0, basis


def cmd_tri(args):
    import flint
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    print("level sizes", [len(l) for l in levels], "time", round(time.time() - t0, 1), flush=True)
    value, cores, constraints = triangular(levels, args.v, args.k, args.sample, args.seed)
    sol = solve_cores(cores, constraints)
    if sol is None:
        print("core constraints inconsistent")
        return
    c0, basis = sol
    d = len(basis)
    print("cores", len(cores), "free parameters", d, "time", round(time.time() - t0, 1), flush=True)
    keys = list(value.keys())
    index = {key: i for i, key in enumerate(keys)}
    def fq(a):
        return flint.fmpq(a.numerator, a.denominator)
    x0 = []
    bas = [[None] * len(keys) for _ in range(d)]
    for i, key in enumerate(keys):
        const, vec = value[key]
        acc = fq(const)
        for j, a in vec.items():
            acc += fq(a) * c0[j]
        x0.append(acc)
        for b in range(d):
            accb = flint.fmpq(0)
            for j, a in vec.items():
                if basis[b][j] != 0:
                    accb += fq(a) * basis[b][j]
            bas[b][i] = accb
    print("parametrized", len(keys), "counts", "time", round(time.time() - t0, 1), flush=True)
    inv = {i: key for key, i in index.items()}
    ti = index[prism_key()]
    if d == 0:
        print("unique solution; prism count", x0[ti])
        return
    lo = reduced_lp(x0, bas, ti, 1.0)
    hi = reduced_lp(x0, bas, ti, -1.0)
    print("reduced LP status", lo.status, hi.status, flush=True)
    if lo.status == 0 and hi.status == 0:
        plo = float(x0[ti]) + sum(float(bas[j][ti]) * lo.x[j] for j in range(d))
        phi = float(x0[ti]) + sum(float(bas[j][ti]) * hi.x[j] for j in range(d))
        print("prism count range", plo, phi, flush=True)
        cert = certificate(x0, bas, inv, ti, hi, -1.0)
        if cert is None:
            print("upper bound: no exact certificate found")
        else:
            const, terms = cert
            print("upper bound exact:", const, "=", float(const), "with", len(terms), "graphs")
            for key, c in terms:
                print("   coefficient", c, "on graph with", key[0], "vertices", len(key[1]), "edges", key[1])


def level_equations(levels, n, v, k):
    eqs = {}
    for key in levels[n]:
        edges = key[1]
        adj = adjacency(n, edges)
        subsets = [()] + [(a,) for a in range(n)] + list(itertools.combinations(range(n), 2))
        for sub in subsets:
            colors = [1 if i in sub else 0 for i in range(n)]
            ck = canon(n, edges, colors)
            if ck not in eqs:
                eqs[ck] = [key, 0, target(v, k, n, adj, sub), {}]
            eqs[ck][1] += 1
    owner = {}
    for key in levels[n + 1]:
        edges = key[1]
        adj = adjacency(n + 1, edges)
        low = [x for x in range(n + 1) if len(adj[x]) <= 2]
        if not low:
            owner[key] = None
            continue
        x = low[0]
        rest = [i for i in range(n + 1) if i != x]
        pos = {old: new for new, old in enumerate(rest)}
        sub_edges = [(pos[a], pos[b]) for a, b in edges if a != x and b != x]
        nb = sorted(pos[a] for a in adj[x])
        colors = [1 if i in nb else 0 for i in range(n)]
        owner[key] = canon(n, sub_edges, colors)
    needed = set(ck for ck in owner.values() if ck is not None)
    for key in levels[n + 1]:
        edges = key[1]
        adj = adjacency(n + 1, edges)
        for x in range(n + 1):
            rest = [i for i in range(n + 1) if i != x]
            pos = {old: new for new, old in enumerate(rest)}
            sub_edges = [(pos[a], pos[b]) for a, b in edges if a != x and b != x]
            nb = sorted(pos[a] for a in adj[x])
            subsets = [()] + [(a,) for a in nb] + list(itertools.combinations(nb, 2))
            for sub in subsets:
                colors = [1 if i in sub else 0 for i in range(n)]
                ck = canon(n, sub_edges, colors)
                if ck in needed:
                    terms = eqs[ck][3]
                    terms[key] = terms.get(key, 0) + 1
    return eqs, owner


def triangular_fast(levels, v, k):
    from fractions import Fraction
    const = {(0, ()): Fraction(1)}
    sparse = {(0, ()): (np.zeros(0, dtype=np.int64), np.zeros(0))}
    cores = []
    t0 = time.time()
    for n in range(len(levels) - 1):
        eqs, owner = level_equations(levels, n, v, k)
        ncore_before = len(cores)
        order = sorted(levels[n + 1], key=lambda z: -edge_count(z))
        for key in order:
            if owner[key] is None:
                cores.append(key)
        ncore = len(cores)
        work = np.zeros(ncore)
        core_id = {key: i for i, key in enumerate(cores)}
        for key in order:
            ck = owner[key]
            if ck is None:
                const[key] = Fraction(0)
                sparse[key] = (np.array([core_id[key]], dtype=np.int64), np.array([1.0]))
                continue
            base, mult, tv, terms = eqs[ck]
            factor = mult * tv
            c = const[base] * factor
            work[:] = 0.0
            idx, val = sparse[base]
            if len(idx):
                work[idx] += factor * val
            for other, m in terms.items():
                if other == key:
                    continue
                c -= m * const[other]
                idx, val = sparse[other]
                if len(idx):
                    work[idx] -= m * val
            m0 = terms[key]
            const[key] = c / m0
            nz = np.nonzero(work)[0]
            sparse[key] = (nz.astype(np.int64), work[nz] / m0)
        print("level", n + 1, "graphs", len(levels[n + 1]), "cores", ncore, "time", round(time.time() - t0, 1), flush=True)
    return const, sparse, cores


def cmd_fast(args):
    from scipy.sparse import csr_matrix
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    print("level sizes", [len(l) for l in levels], "time", round(time.time() - t0, 1), flush=True)
    const, sparse, cores = triangular_fast(levels, args.v, args.k)
    d = len(cores)
    keys = list(const.keys())
    rows, cols, vals, h = [], [], [], []
    nnz = 0
    for r, key in enumerate(keys):
        idx, val = sparse[key]
        c = float(const[key])
        scale = max(abs(c), float(np.abs(val).max()) if len(val) else 0.0, 1e-300)
        rows.extend([r] * len(idx))
        cols.extend(idx.tolist())
        vals.extend((-val / scale).tolist())
        h.append(c / scale)
        nnz += len(idx)
    G = csr_matrix((vals, (rows, cols)), shape=(len(keys), d))
    print("rows", len(keys), "free parameters", d, "nonzeros", nnz, "time", round(time.time() - t0, 1), flush=True)
    core_id = {key: i for i, key in enumerate(cores)}
    target_key = prism_key()
    cvec = np.zeros(d)
    cvec[core_id[target_key]] = 1.0
    for name, sense in (("max", -1.0), ("min", 1.0)):
        res = linprog(sense * cvec, A_ub=G, b_ub=np.array(h), bounds=(None, None), method="highs")
        print(name, "status", res.status, "prism", None if res.status != 0 else res.x[core_id[target_key]],
              "time", round(time.time() - t0, 1), flush=True)
        if res.status == 0 and name == "max":
            marg = res.ineqlin.marginals
            tight = [i for i in np.argsort(marg) if marg[i] < -1e-9]
            print("active rows", len(tight), "by vertex count",
                  sorted({n: sum(1 for i in tight if keys[i][0] == n) for n in set(keys[i][0] for i in tight)}.items()))


def row_generation(keys, const, sparse, d, t0):
    from scipy.sparse import csr_matrix, hstack
    lengths = np.array([len(sparse[key][0]) for key in keys], dtype=np.int64)
    indptr = np.zeros(len(keys) + 1, dtype=np.int64)
    np.cumsum(lengths, out=indptr[1:])
    indices = np.empty(indptr[-1], dtype=np.int32)
    data = np.empty(indptr[-1], dtype=np.float64)
    h = np.empty(len(keys))
    for r, key in enumerate(keys):
        idx, val = sparse[key]
        c = float(const[key])
        scale = max(abs(c), float(np.abs(val).max()) if len(val) else 0.0, 1e-300)
        indices[indptr[r]:indptr[r + 1]] = idx
        data[indptr[r]:indptr[r + 1]] = -val / scale
        h[r] = c / scale
    sparse.clear()
    G = csr_matrix((data, indices, indptr), shape=(len(keys), d))
    free = (lengths > 0).astype(np.float64)
    print("rows", len(keys), "free parameters", d, "nonzeros", int(indptr[-1]), "time", round(time.time() - t0, 1), flush=True)
    if (h[lengths == 0] < 0).any():
        print("infeasible: a determined count is negative")
        return
    order = np.argsort(lengths)
    active = np.zeros(len(keys), dtype=bool)
    active[order[lengths[order] > 0][:4000]] = True
    rng = np.random.default_rng(1)
    pool = np.where(lengths > 0)[0]
    active[rng.choice(pool, size=min(4000, len(pool)), replace=False)] = True
    obj = np.zeros(d + 1)
    obj[d] = -1.0
    for it in range(200):
        rows = np.where(active)[0]
        A = hstack([G[rows], csr_matrix(free[rows].reshape(-1, 1))]).tocsr()
        res = linprog(obj, A_ub=A, b_ub=h[rows], bounds=[(-1e6, 1e6)] * d + [(None, 1.0)], method="highs")
        if res.status != 0:
            print("iteration", it, "active rows", len(rows), "status", res.status, res.message.split("\n")[0][:80],
                  "time", round(time.time() - t0, 1), flush=True)
            print("the system of counting conditions has no solution" if res.status == 2 else "no verdict")
            return
        x = res.x[:d]
        viol = G @ x - h
        bad = np.where((viol > 1e-7) & ~active)[0]
        print("iteration", it, "active rows", len(rows), "slack", round(float(res.x[d]), 6), "violated rows", len(bad),
              "time", round(time.time() - t0, 1), flush=True)
        if len(bad) == 0:
            print("the counting conditions have a solution (numerically); largest uniform relative slack", float(res.x[d]))
            return
        worst = bad[np.argsort(-viol[bad])[:3000]]
        active[worst] = True
    print("no verdict after 200 iterations")


def cmd_feasible(args):
    from scipy.sparse import csr_matrix
    global LAM, MU
    LAM, MU = args.lam, args.mu
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    print("parameters", (args.v, args.k, LAM, MU), "level sizes", [len(l) for l in levels],
          "time", round(time.time() - t0, 1), flush=True)
    const, sparse, cores = triangular_fast(levels, args.v, args.k)
    d = len(cores)
    keys = list(const.keys())
    if args.rowgen:
        return row_generation(keys, const, sparse, d, t0)
    rows, cols, vals, h, free = [], [], [], [], []
    negative = []
    for r, key in enumerate(keys):
        idx, val = sparse[key]
        c = float(const[key])
        if len(idx) == 0 and const[key] < 0:
            negative.append((key, const[key]))
        scale = max(abs(c), float(np.abs(val).max()) if len(val) else 0.0, 1e-300)
        rows.extend([r] * len(idx))
        cols.extend(idx.tolist())
        vals.extend((-val / scale).tolist())
        h.append(c / scale)
        free.append(1.0 if len(idx) else 0.0)
    forbidden = []
    if args.psd:
        import math
        disc = (LAM - MU) ** 2 + 4 * (args.k - MU)
        root = math.sqrt(disc)
        er, es = ((LAM - MU) + root) / 2, ((LAM - MU) - root) / 2
        for r, key in enumerate(keys):
            n = key[0]
            if n < 2:
                continue
            a = np.zeros((n, n))
            for x, y in key[1]:
                a[x, y] = a[y, x] = 1.0
            ok = True
            for own, other in ((es, er), (er, es)):
                den = (own - other) * (own - args.k)
                m = ((args.k - MU + other * args.k) * np.eye(n) + (LAM - MU - other - args.k) * a + MU * np.ones((n, n))) / den
                if np.linalg.eigvalsh(m).min() < -1e-8:
                    ok = False
            if not ok:
                forbidden.append(r)
        by = {}
        for r in forbidden:
            by[keys[r][0]] = by.get(keys[r][0], 0) + 1
        print("graphs whose Gram matrix in an eigenspace is not positive semidefinite, by vertex count:", sorted(by.items()), flush=True)
    print("graphs", len(keys), "free parameters", d, "determined counts that are negative", len(negative), flush=True)
    for key, value in negative[:5]:
        print("  negative determined count:", key[0], "vertices", len(key[1]), "edges", value)
    if d == 0:
        print("all counts are determined; feasible" if not negative else "infeasible: a determined count is negative")
        return
    G = csr_matrix((vals, (rows, cols)), shape=(len(keys), d))
    A_eq = None
    b_eq = None
    if forbidden:
        bad_const = [r for r in forbidden if len(sparse[keys[r]][0]) == 0 and const[keys[r]] != 0]
        print("forbidden graphs with a determined non-zero count:", len(bad_const), flush=True)
        if bad_const:
            key = keys[bad_const[0]]
            print("  example:", key[0], "vertices", len(key[1]), "edges", "count", const[key], key[1])
        A_eq = -G[forbidden]
        b_eq = -np.array(h)[forbidden]
    res = linprog(np.zeros(d), A_ub=G, b_ub=np.array(h), A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
    print("feasibility status", res.status, res.message.split("\n")[0][:80], "time", round(time.time() - t0, 1), flush=True)
    if forbidden:
        return
    from scipy.sparse import hstack
    A = hstack([G, csr_matrix(np.array(free).reshape(-1, 1))]).tocsr()
    obj = np.zeros(d + 1)
    obj[d] = -1.0
    res2 = linprog(obj, A_ub=A, b_ub=np.array(h), bounds=[(None, None)] * d + [(None, 1.0)], method="highs")
    print("largest uniform relative slack", None if res2.status != 0 else res2.x[d], "status", res2.status,
          "time", round(time.time() - t0, 1), flush=True)


def is_prism(adj, t1, t2):
    t1 = list(t1)
    t2 = list(t2)
    for a in t1:
        if not all(b in adj[a] for b in t1 if b != a):
            return False
    for a in t2:
        if not all(b in adj[a] for b in t2 if b != a):
            return False
    cross = [(a, b) for a in t1 for b in t2 if b in adj[a]]
    if len(cross) != 3:
        return False
    return len(set(a for a, _ in cross)) == 3 and len(set(b for _, b in cross)) == 3


def prism_pairs_weight(key):
    n, edges = key[0], key[1]
    adj = adjacency(n, edges)
    verts = range(n)
    total = 0
    for t in itertools.combinations(verts, 3):
        rest = [x for x in verts if x not in t]
        if len(rest) != 6:
            continue
        first = rest[0]
        for pair in itertools.combinations(rest[1:], 2):
            t1 = (first,) + pair
            t2 = tuple(x for x in rest if x not in t1)
            if is_prism(adj, t, t1) and is_prism(adj, t, t2):
                total += 1
    return total


def cmd_convex(args):
    from scipy.sparse import csr_matrix, vstack
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    const, sparse, cores = triangular_fast(levels, args.v, args.k)
    d = len(cores)
    keys = list(const.keys())
    rows, cols, vals, h = [], [], [], []
    for r, key in enumerate(keys):
        idx, val = sparse[key]
        c = float(const[key])
        scale = max(abs(c), float(np.abs(val).max()) if len(val) else 0.0, 1e-300)
        rows.extend([r] * len(idx))
        cols.extend(idx.tolist())
        vals.extend((-val / scale).tolist())
        h.append(c / scale)
    G = csr_matrix((vals, (rows, cols)), shape=(len(keys), d))
    h = np.array(h)
    core_id = {key: i for i, key in enumerate(cores)}
    pid = core_id[prism_key()]
    qvec = np.zeros(d)
    qconst = 0.0
    nw = 0
    for key in levels[9]:
        w = prism_pairs_weight(key)
        if w:
            nw += 1
            idx, val = sparse[key]
            qvec[idx] += w * val
            qconst += w * float(const[key])
    lines = args.v * args.k // 6
    print("graphs with two prisms on a common line", nw, "lines", lines, "time", round(time.time() - t0, 1), flush=True)
    cvec = np.zeros(d)
    cvec[pid] = 1.0
    res = linprog(-cvec, A_ub=G, b_ub=h, bounds=(None, None), method="highs")
    top = res.x[pid]
    print("linear bound", top)
    resq = linprog(-qvec, A_ub=G, b_ub=h, bounds=(None, None), method="highs")
    print("max of pair count overall", qconst + qvec @ resq.x)
    def feasible(p):
        need = 2.0 * p * p / lines - p
        A_eq = csr_matrix(cvec.reshape(1, -1))
        scale = max(np.abs(qvec).max(), 1.0)
        G2 = vstack([G, csr_matrix((-qvec / scale).reshape(1, -1))]).tocsr()
        h2 = np.concatenate([h, [(qconst - need) / scale]])
        r = linprog(np.zeros(d), A_ub=G2, b_ub=h2, A_eq=A_eq, b_eq=[p], bounds=(None, None), method="highs")
        return r.status == 0
    lo, hi = 0.0, top
    for _ in range(40):
        mid = (lo + hi) / 2
        if feasible(mid):
            lo = mid
        else:
            hi = mid
    print("bound with second moment over lines", lo, hi, "time", round(time.time() - t0, 1))


def cmd_ranges(args):
    from scipy.sparse import csr_matrix
    t0 = time.time()
    levels = enumerate_levels(args.levels, args.k)
    const, sparse, cores = triangular_fast(levels, args.v, args.k)
    d = len(cores)
    keys = list(const.keys())
    rows, cols, vals, h = [], [], [], []
    for r, key in enumerate(keys):
        idx, val = sparse[key]
        c = float(const[key])
        scale = max(abs(c), float(np.abs(val).max()) if len(val) else 0.0, 1e-300)
        rows.extend([r] * len(idx))
        cols.extend(idx.tolist())
        vals.extend((-val / scale).tolist())
        h.append(c / scale)
    G = csr_matrix((vals, (rows, cols)), shape=(len(keys), d))
    h = np.array(h)
    out = []
    for key in keys:
        if key[0] < args.minsize:
            continue
        idx, val = sparse[key]
        if len(idx) == 0:
            continue
        cvec = np.zeros(d)
        cvec[idx] = val
        sc = np.abs(val).max()
        lo = linprog(cvec / sc, A_ub=G, b_ub=h, bounds=(None, None), method="highs")
        hi = linprog(-cvec / sc, A_ub=G, b_ub=h, bounds=(None, None), method="highs")
        if lo.status != 0 or hi.status != 0:
            continue
        a = float(const[key]) + lo.fun * sc
        b = float(const[key]) - hi.fun * sc
        out.append((a, b, key))
    forced = [(a, b, key) for a, b, key in out if a > 1e-6 * max(1.0, abs(b))]
    print("graphs with a varying count", len(out), "of which forced positive", len(forced), "time", round(time.time() - t0, 1))
    for a, b, key in sorted(forced, key=lambda z: (z[2][0], -len(z[2][1])))[: args.show]:
        print(key[0], "vertices", len(key[1]), "edges", degree_sequence(key), "triangles", triangles(key), "range", round(a, 3), round(b, 3))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("control")
    c.add_argument("--levels", type=int, default=6)
    c.set_defaults(fn=cmd_control)
    r = sub.add_parser("range")
    r.add_argument("--levels", type=int, default=7)
    r.add_argument("--v", type=int, default=99)
    r.add_argument("--k", type=int, default=14)
    r.add_argument("--target", default="prism")
    r.set_defaults(fn=cmd_range)
    t = sub.add_parser("tri")
    t.add_argument("--levels", type=int, default=7)
    t.add_argument("--v", type=int, default=99)
    t.add_argument("--k", type=int, default=14)
    t.add_argument("--sample", type=int, default=0)
    t.add_argument("--seed", type=int, default=1)
    t.set_defaults(fn=cmd_tri)
    q = sub.add_parser("fast")
    q.add_argument("--levels", type=int, default=7)
    q.add_argument("--v", type=int, default=99)
    q.add_argument("--k", type=int, default=14)
    q.set_defaults(fn=cmd_fast)
    fe = sub.add_parser("feasible")
    fe.add_argument("--levels", type=int, default=8)
    fe.add_argument("--v", type=int, default=99)
    fe.add_argument("--k", type=int, default=14)
    fe.add_argument("--lam", type=int, default=1)
    fe.add_argument("--mu", type=int, default=2)
    fe.add_argument("--psd", action="store_true")
    fe.add_argument("--rowgen", action="store_true")
    fe.set_defaults(fn=cmd_feasible)
    cv = sub.add_parser("convex")
    cv.add_argument("--levels", type=int, default=9)
    cv.add_argument("--v", type=int, default=99)
    cv.add_argument("--k", type=int, default=14)
    cv.set_defaults(fn=cmd_convex)
    rg = sub.add_parser("ranges")
    rg.add_argument("--levels", type=int, default=9)
    rg.add_argument("--v", type=int, default=99)
    rg.add_argument("--k", type=int, default=14)
    rg.add_argument("--minsize", type=int, default=6)
    rg.add_argument("--show", type=int, default=60)
    rg.set_defaults(fn=cmd_ranges)
    f = sub.add_parser("float")
    f.add_argument("--levels", type=int, default=7)
    f.add_argument("--v", type=int, default=99)
    f.add_argument("--k", type=int, default=14)
    f.set_defaults(fn=cmd_float)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
