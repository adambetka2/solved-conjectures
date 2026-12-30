import argparse
import hashlib
import itertools

import igraph
import networkx as nx
import numpy as np

import sister_graphs as sg


def valid(M):
    return ((M == 0)|(M == 1)).all() and (M@M == 20*np.eye(243, dtype=int)-M+2).all()


def hyperplane_switches():
    P = np.array(list(itertools.product(range(3), repeat=5)))
    idx = lambda a: (np.asarray(a) % 3)@(3**np.arange(4, -1, -1))
    A = sg.build(1)[0]
    half = [d for d in P[np.flatnonzero(A[0])] if tuple(d) < tuple((-d) % 3)]
    out, label = [], []
    for p in P:
        if not any(p) or p[np.flatnonzero(p)[0]] != 1:
            continue
        inn = [d for d in half if (d@p) % 3 == 0]
        if len(inn) != 5:
            continue
        s = next(s for s in itertools.product((1, -1), repeat=5) if not (sum(a*d for a, d in zip(s, inn)) % 3).any())
        r = [a*d for a, d in zip(s, inn)]
        for level in range(3):
            V = P[(P@p) % 3 == level]
            for f in range(5):
                N = np.zeros((243, 243), np.int64)
                for i in range(5):
                    for e in (1, -1):
                        if i != f:
                            N[idx(V), idx(V+e*r[i])] -= 1
                            N[idx(V), idx(V+e*(r[i]-r[f]))] += 1
                out.append(N)
                label.append(("".join(map(str, p)), level, "".join(map(str, r[f] % 3))))
    return A, out, label


def tris(M):
    i, j = np.nonzero(np.triu(M)); k = np.argmax(M[i]&M[j], axis=1); m = j < k
    R = np.zeros((m.sum(), 243), np.float32); r = np.arange(m.sum())
    for q in (i, j, k): R[r, q[m]] = 1
    return R
def fingerprint(M):
    R = tris(M); J = R@M.astype(np.float32)@R.T; meet = R@R.T; P = (J == 3)&(meet == 0)
    d = P.sum(1); Pf = P.astype(np.float32); d2 = np.rint(Pf@(d+0.0)).astype(int); t3 = np.rint(((Pf@Pf)*Pf).sum(1)).astype(int)
    lab = d*10**8+d2*10**3+t3
    v = np.sort(np.where(R.T > 0, lab, 0), axis=1)[:, -11:]
    return int(d.sum()//2), hashlib.md5(np.array(sorted(map(tuple, v))).tobytes()+np.sort(lab).tobytes()).hexdigest()


def switches(M):
    v = 243; nb = [np.flatnonzero(r).tolist() for r in M]; adj = [set(q) for q in nb]
    third = {}
    for x in range(v):
        for y in nb[x]: third[x, y] = next(iter(adj[x]&adj[y]))
    tr = [sorted({tuple(sorted((y, third[x, y]))) for y in nb[x]}) for x in range(v)]
    def across(x, y, t):
        a, b = t; p = next((q for q in adj[y]&adj[a] if q != x), None); r = next((q for q in adj[y]&adj[b] if q != x), None)
        return tuple(sorted((p, r))) if p is not None and r is not None and r in adj[p] else None
    def grid(x, s, t):
        u, w = across(x, s[0], t), across(x, s[1], t)
        return u is not None and w is not None and M[u[0], w[0]]+M[u[0], w[1]] == 1 and M[u[1], w[0]]+M[u[1], w[1]] == 1
    out, sets = [], set()
    for x in range(v):
        g = nx.Graph(); g.add_nodes_from(tr[x]); g.add_edges_from((s, t) for s, t in itertools.combinations(tr[x], 2) if grid(x, s, t))
        cl = {tuple(sorted(c)) for q in nx.find_cliques(g) if len(q) >= 5 for c in itertools.combinations(q, 5)}
        for c in cl:
            lab = {x: dict(enumerate(c))}; st = [x]; good = True
            while st and good:
                y = st.pop()
                for i, t in lab[y].items():
                    for a in t:
                        other = {i: tuple(sorted((y, t[0] if a == t[1] else t[1])))}
                        for j, s in lab[y].items():
                            if j != i:
                                q = across(y, a, s)
                                if q is None: good = False; break
                                other[j] = q
                        if not good: break
                        if a in lab:
                            if lab[a] != other: good = False; break
                        else:
                            lab[a] = other; st.append(a)
                            if len(lab) > 81: good = False; break
                    if not good: break
            if not good or len(lab) != 81: continue
            key = (frozenset(lab), frozenset((y, i2) for y in [min(lab)] for i2 in lab[y].values()))
            if key in sets: continue
            sets.add(key)
            for f in range(5):
                N = trade(lab, f)
                if N is not None and valid(M+N): out.append(N)
    return out
def trade(lab, f):
    y0 = min(lab)
    dirs = {y0: {i: lab[y0][i][0] for i in range(5)}}; st = [y0]
    def third(t, y, a): return t[0] if t[1] == a else t[1]
    while st:
        y = st.pop()
        for i in range(5):
            a = dirs[y][i]; b = third(lab[y][i], y, a)
            nd = {i: b}
            for j in range(5):
                if j != i:
                    p = dirs[y][j]; nd[j] = next(q for q in lab[a][j] if q in lab[p][i])
            if a in dirs:
                if dirs[a] != nd: return None
            else: dirs[a] = nd; st.append(a)
    if len(dirs) != 81: return None
    fw = dirs; bw = {y: {i: third(lab[y][i], y, fw[y][i]) for i in range(5)} for y in fw}
    for sgn in itertools.product((0, 1), repeat=5):
        if sgn[0]: continue
        y = y0
        for i in range(5): y = (bw if sgn[i] else fw)[y][i]
        if y == y0: break
    else: return None
    N = np.zeros((243, 243), np.int64)
    mv = lambda y, i, s: (bw if sgn[i]^s else fw)[y][i]
    for y in fw:
        for i in range(5):
            if i == f: continue
            for s in (0, 1): N[y, mv(y, i, s)] -= 1; N[y, mv(mv(y, i, s), f, 1-s)] += 1
    return N


def families():
    A, T, label = hyperplane_switches()
    F = np.array(T, dtype=np.float32)
    print("switches of G1", len(T), "valid", all(valid(A+N) for N in T))

    def compatible(i, js):
        C = F[i]@F[js]
        M = A+F[i]+F[js]
        return (np.abs(C+np.transpose(C, (0, 2, 1))).max((1, 2)) == 0)&((M == 0)|(M == 1)).all((1, 2))

    near = [j for k in range(0, 990, 99) for j, c in zip(range(k, k+99), compatible(0, list(range(k, k+99)))) if c]
    g = nx.Graph((i, j) for i, a in enumerate(near) for j, c in enumerate(compatible(a, near)) if c and i != j)
    subsets = {s for c in nx.find_cliques(g) for r in range(1, len(c)+1) for s in itertools.combinations(sorted(c), r)}
    print("compatible with the first", len(near), "families through the first", len(subsets)+1)
    found = {fingerprint(A+T[0]): (0,)}
    for s in sorted(subsets, key=lambda s: (len(s), s)):
        found.setdefault(fingerprint(A+T[0]+sum(T[near[q]] for q in s)), (0,)+tuple(near[q] for q in s))
    graphs = {n: igraph.Graph.Adjacency(sg.build(n)[0].tolist(), mode="undirected") for n in range(1, 9)}
    for s in found.values():
        M = A+sum(T[i] for i in s)
        h = igraph.Graph.Adjacency(M.tolist(), mode="undirected")
        print(valid(M), "isomorphic to", [f"G{n}" for n, k in graphs.items() if k.isomorphic(h)], [label[i] for i in s])


def closure(start):
    names = {fingerprint(sg.build(n)[0]): f"G{n}" for n in range(1, 9)}
    M = sg.build(start)[0]
    N = switches(M)
    seen = {}
    for n in N:
        k = names.get(fingerprint(M+n), "unlisted")
        seen[k] = seen.get(k, 0)+1
    print(f"G{start} switches {len(N)} lead to {dict(sorted(seen.items()))}")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("start", type=int, nargs="?", choices=range(1, 9))
    o = a.parse_args()
    closure(o.start) if o.start else families()
