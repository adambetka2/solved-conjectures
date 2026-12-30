import argparse
import itertools
import random
import time

import numpy as np
import scipy.sparse as sp

import sister_graphs as sg


def pair_sums(g, sets):
    i, j = [], []
    for a, s in enumerate(sets):
        for x, y in itertools.combinations(sorted(s), 2):
            z = g.value(x, y)
            if z:
                i.append(a), j.append(z[0])
    return sp.csr_matrix((np.ones(len(i)), (i, j)), (len(sets), len(g.S)))


def edge_shifts(g):
    e = g.edge
    K = np.zeros((g.v+len(g.tri), len(g.E)))
    for (a, b), t in g.ei.items():
        K[a, t] = K[b, t] = 1
    for a, (x, y, z) in enumerate(g.tri):
        K[g.v+a, [e(x, y), e(y, z), e(x, z)]] = 1
    w, U = np.linalg.eigh(K.T@K)
    q = [t for x, y, u, z in g.S for t in (e(x, u), e(u, y), e(y, z), e(z, x))]
    side = sp.csr_matrix((np.ones(len(q)), (np.repeat(np.arange(len(g.S)), 4), q)), (len(g.S), len(g.E)))
    return side@U[:, w < 1e-8]


def orbits(g, group):
    seen, out = np.zeros(g.v, bool), []
    for x in range(g.v):
        if not seen[x]:
            c = sorted({int(h[x]) for h in group})
            seen[c] = True
            out.append(c)
    return out


def subgroups(g, order):
    n = len(g.H)
    kernels = {tuple(np.flatnonzero(abs(c-1) < 1e-9)) for c in sg.characters(g.H)}
    front = {tuple(range(n))}
    while front and max(map(len, front)) > order:
        front = {tuple(sorted(set(a)&set(b))) for a in front for b in kernels}
        front = {f for f in front if len(f) >= order}
        if all(len(f) == order for f in front):
            break
        front = {f for f in front if len(f) < n}
    return sorted(f for f in front if len(f) == order)


def invariant_sets(g, group, faces):
    o = orbits(g, group)
    m = len(o)
    Q = np.array([[g.A[c[0], d].sum() for d in o] for c in o], float)
    for value in (4, -5):
        _, w, V = np.linalg.svd(Q-value*np.eye(m))
        M = np.vstack([np.ones(m), V[w < 1e-8]])
        d = len(M)
        if d > 17:
            continue
        r = 0
        for c in range(m):
            p = r+np.argmax(abs(M[r:, c]))
            if abs(M[p, c]) < 1e-8:
                continue
            M[[r, p]] = M[[p, r]]
            M[r] /= M[r, c]
            for i in range(d):
                if i != r:
                    M[i] -= M[i, c]*M[r]
            r += 1
            if r == d:
                break
        X = ((np.arange(1 << d)[:, None] >> np.arange(d))&1).astype(float)@M
        for x in np.rint(X[(np.minimum(abs(X), abs(X-1)) < 1e-6).all(1)]).astype(int):
            f = np.zeros(g.v, int)
            f[[a for i in np.flatnonzero(x) for a in o[i]]] = 1
            if 0 < f.sum() < g.v and not (faces@f == 2).any():
                yield value, tuple(np.flatnonzero(f))


def periods(g, order, count, limit):
    faces = np.array([[int(a in t) for a in range(g.v)] for t in g.tri])
    pick = subgroups(g, order)
    total = len(pick)
    random.Random(0).shuffle(pick)
    found = {}
    for k in pick[:count]:
        for value, s in invariant_sets(g, [g.H[i] for i in k], faces):
            found[s] = value
    kinds = {}
    for s, value in found.items():
        kinds[len(s), value] = kinds.get((len(s), value), 0)+1
    sets = sorted(found)
    random.Random(1).shuffle(sets)
    basis, shifts = list(g.blocks(1)), edge_shifts(g)
    F, T = pair_sums(g, sg.grids(g.A, g.nb)), pair_sums(g, sets[:limit])
    rank = lambda M: sg.rk(g.apply(M, basis))
    dim = sum(U.shape[1]*(1 if real else 2) for real, _, U in basis)-sg.rk(shifts)
    print(f"G{g.n} subgroups {min(count, total)} of {total}, tight sets {len(found)} {dict(sorted(kinds.items()))}, sum on edge shifts {abs(T@shifts).max():.1e}")
    print(f"  periods and constant {dim}, grids {rank(F)}, tight sets {rank(T)}, both {rank(sp.vstack([F, T]))}")


def residues(trials):
    rng, seen = np.random.default_rng(0), {}
    for _ in range(trials):
        n = int(rng.integers(1, 13))
        L = np.triu((rng.random((n, n)) < rng.random()*0.6).astype(int), 1)
        L += L.T
        if np.linalg.matrix_rank(33*np.eye(n)+22*L-3) < n:
            key = (n % 8, int(L.sum()) % 4)
            assert (n-3-2*L.sum()) % 8 == 0
            seen[key] = seen.get(key, 0)+1
    print("dependent cases by grids mod 8 and ordered line pairs mod 4", dict(sorted(seen.items())))


def gewirtz():
    squares = {i*i % 23 for i in range(1, 23)}
    code = [0]
    for shift in range(23):
        w = sum(1 << ((i+shift) % 23) for i in range(1, 23) if i not in squares)
        w |= (bin(w).count("1") % 2) << 23
        if w not in code:
            code += [w^c for c in code]
    if (1 << 24)-1 not in code:
        code += [c^((1 << 24)-1) for c in code]
    blocks = [w&((1 << 22)-1) for w in code if bin(w).count("1") == 8 and w >> 22 == 3 and not w&1]
    return np.array([[int(a&b == 0) for b in blocks] for a in blocks])


def symmetric():
    import igraph
    A = gewirtz()
    v, one = len(A), np.eye(len(A), dtype=int)
    assert v == 56 and (A@A == 8*one-2*A+2).all()
    S, idx, nb = sg.squares(A)
    rows = {1: [], -1: []}
    for sign, M in rows.items():
        for x in range(v):
            for y in range(x, v):
                r = np.zeros(len(S))
                terms = [(int(i), y, 1) for i in nb[x]]+[(x, int(i), -sign) for i in nb[y]]
                for i, j, w in terms+([(x, y, 2)] if sign < 0 else []):
                    z = idx.get((min(i, j), max(i, j)))
                    if z:
                        r[z[0]] += w*(z[1] if sign < 0 else 1)
                M.append(r)
    C, M = (sg.nullspace(np.array(rows[s]))[0] for s in (1, -1))
    G = igraph.Graph.Adjacency(A.tolist(), mode="undirected")
    gens, rng = [np.array(p) for p in G.automorphism_group()], np.random.default_rng(1)
    p, traces = np.arange(v), []
    for _ in range(3000):
        p = p[gens[rng.integers(len(gens))]]
        r = np.zeros(len(S))
        for a in range(v):
            z = idx.get((min(a, int(p[a])), max(a, int(p[a]))))
            if z:
                r[z[0]] += 1
        traces.append(r)
    sets = [set(c) for c in G.largest_independent_vertex_sets()]
    sums = np.array([[(x in c and y in c)+(u in c and w in c) for x, y, u, w in S] for c in sets], float)
    print(f"Gewirtz m={M.shape[1]} periods and constant {C.shape[1]}, {len(sets)} independent sets of size {len(sets[0])} of rank {sg.rk(sums@C)}, automorphisms {G.count_automorphisms()} of rank {sg.rk(np.array(traces)@C)}")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("graph", choices=["residues", "gewirtz"]+[str(i) for i in range(1, 9)])
    a.add_argument("--order", type=int, default=9)
    a.add_argument("--count", type=int, default=13)
    a.add_argument("--limit", type=int, default=3000)
    o = a.parse_args()
    t = time.time()
    if o.graph == "residues":
        residues(60000)
    elif o.graph == "gewirtz":
        symmetric()
    else:
        periods(sg.Graph(int(o.graph)), o.order, o.count, o.limit)
    print(f"  {time.time()-t:.0f}s")
