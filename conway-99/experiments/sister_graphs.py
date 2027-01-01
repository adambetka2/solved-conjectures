import argparse
import itertools
import time

import numpy as np
import scipy.sparse as sp

F = lambda s: tuple(int(c) for c in s)
V4 = list(itertools.product(range(3), repeat=4)); ix = {p: i for i, p in enumerate(V4)}
ad = lambda a, b: tuple((x+y) % 3 for x, y in zip(a, b))
ng = lambda a: tuple((-x) % 3 for x in a)
Q = lambda x: (x[0]*x[1]-x[0]*x[2]-x[0]*x[3]+x[1]*x[2]-x[1]*x[3]+x[2]*x[3]) % 3
Bf = lambda x, y: (Q(ad(x, y))-Q(x)-Q(y)) % 3
DP = [F(s) for s in "0001 0010 0100 0121 1000 1022 1102 1111 1210 1221".split()]
c = dict(zip(DP, [0, 0, 0, 2, 0, 2, 1, 0, 2, 1])); c.update({ng(d): (-c[d]) % 3 for d in DP})
D = DP+[ng(d) for d in DP]
def eps(x):
    P = [d for d in D if Bf(x, d) == 0]; assert len(P) == 8
    sol = [R for R in itertools.combinations(P, 4)
           if all(sum(t) % 3 == 0 for t in zip(*R)) and all(ng(r) not in R for r in R)]
    assert len(sol) == 2
    return {d: (-sum(c[e] for e in next(R for R in sol if d in R))) % 3 for d in P}
def cover(b):
    A = np.zeros((243, 243), np.int64)
    for x in V4:
        for s in range(3):
            i = 3*ix[x]+s
            for t in range(3):
                if t != s: A[i, 3*ix[x]+t] = 1
            for d in D: A[i, 3*ix[ad(x, d)]+(s+b(x, d)) % 3] = 1
    return A
def covshift(W):
    return [np.array([3*ix[ad(x, w)]+(s+t) % 3 for x in V4 for s in range(3)]) for w in W for t in range(3)]
def span(gs):
    W = {(0, 0, 0, 0)}
    for g in gs: W = {ad(w, tuple((k*a) % 3 for a in g)) for w in W for k in range(3)}
    return sorted(W)
def g1(): return cover(lambda x, d: c[d]), covshift(V4)
def g2():
    E = {x: eps(x) for x in V4 if Q(x)}
    return cover(lambda x, d: c[d]+(E[x].get(d, 0) if Q(x) else 0)), covshift([(0, 0, 0, 0)])
def g3():
    T = ["0000012010", "0200112020", "0200100220", "2212122001", "0200112020", "1200112020", "0120212020", "0200111122", "0201112020"]
    tau = {(i//3, i % 3): dict(zip(DP, F(t))) for i, t in enumerate(T)}
    ka = lambda x: ((x[0]+x[1]-x[2]) % 3, x[3])
    b = lambda x, d: tau[ka(x)][d] if d in tau[(0, 0)] else -tau[ka(ad(x, d))][ng(d)]
    return cover(b), covshift(span([F("0110"), F("1010")]))
def g4():
    z = F("0011"); e = eps(z)
    return (cover(lambda x, d: c[d]-(e.get(d, 0) if Bf(x, z) != 1 else 0)),
            covshift([w for w in V4 if Bf(w, z) == 0]))
def sl(s): return [F(t) for t in s.split()]
def pm(s): return sl(s)+[ng(t) for t in sl(s)]
D01, D02, D12 = sl("0000 0112 1022 1201 2121 2210"), sl("0000 0112 1021 1202 2120 2211"), sl("0112 0221 1010 1101 2022 2200")
def tri(blocks, W):
    A = np.zeros((243, 243), np.int64)
    for i in range(3):
        for j in range(i, 3):
            for g in V4:
                for d in blocks(i, j, g):
                    a, b = 81*i+ix[g], 81*j+ix[ad(g, d)]; A[a, b] = 1; A[b, a] = 1
    return A, [np.array([81*i+ix[ad(g, w)] for i in range(3) for g in V4]) for w in W]
def g5():
    t = {(0, 0): pm("0001 0010 0100 1000 1111"), (1, 1): pm("0001 0012 0102 1002 1112"),
         (2, 2): pm("0010 0012 0120 1020 1121"), (0, 1): D01, (0, 2): D02, (1, 2): D12}
    return tri(lambda i, j, g: t[i, j], V4)
def g678(D00):
    l = lambda g: (g[0]+2*g[1]+g[2]) % 3
    T = {(1, 1): ["1020 1200 2000 2001 2010 2021 2111", "0001 0002 1012 2021", "1000 1002 1012 1020 1222 2010 2100"],
         (2, 2): ["0001 0002 0021 0102 2001 2021 2221", "1012 1020 2010 2021", "0001 0002 0012 0201 1002 1012 1112"],
         (1, 2): ["0112 0221 1000 1001 1010 1101 1220 2101 2200", "0010 0022 0100 0112 0202 0221 1000 1101 1110 2002 2200 2222",
                  "0112 0221 1101 1201 2001 2002 2022 2112 2200"]}
    T = {k: [sl(s) for s in v] for k, v in T.items()}; D0 = pm(D00)
    f = lambda i, j, g: D0 if (i, j) == (0, 0) else D01 if (i, j) == (0, 1) else D02 if (i, j) == (0, 2) else T[i, j][l(g)]
    return tri(f, [w for w in V4 if l(w) == 0])
G = {1: g1, 2: g2, 3: g3, 4: g4, 5: g5, 6: lambda: g678("0001 0010 0100 1000 1111"),
     7: lambda: g678("1111 1112 1121 1211 1222"), 8: lambda: g678("1000 1002 1020 1200 1222")}
def rook():
    P = list(itertools.product(range(3), repeat=2))
    A = np.array([[int((p[0] == q[0]) != (p[1] == q[1])) for q in P] for p in P])
    return A, [np.arange(9)]
G[0] = rook
def build(n):
    A, H = G[n](); v = len(A); k = A[0].sum()
    assert (A == A.T).all() and (A@A == (k-2)*np.eye(v, dtype=int)-A+2).all(), "not srg"
    for h in H: assert (A[np.ix_(h, h)] == A).all(), "group"
    return A, H
def squares(A):
    v = len(A); nb = [np.flatnonzero(r) for r in A]; sq = {}
    for x in range(v):
        for y in range(x+1, v):
            if A[x, y]: continue
            u, w = np.intersect1d(nb[x], nb[y])
            sq[x, y] = (int(u), int(w))
    S = []; idx = {}
    for (x, y), (u, w) in sq.items():
        if (x, y) < (u, w): idx[x, y] = (len(S), 1); idx[u, w] = (len(S), -1); S.append((x, y, u, w))
    return S, idx, nb
def nullspace(M, tol=1e-7):
    g = M.conj().T@M; w, U = np.linalg.eigh(g); r = int((w < tol*max(1, w[-1])).sum())
    gap = (w[r-1] if r else 0, w[r] if r < len(w) else np.inf)
    return U[:, :r], gap
def rk(M):
    if 0 in M.shape: return 0
    g = M@M.conj().T if M.shape[0] < M.shape[1] else M.conj().T@M
    w = np.linalg.eigvalsh(g); return int((w > 1e-8*max(1, w[-1])).sum())
def characters(H):
  
    base = [int(h[0]) for h in H]; pos = {b: i for i, b in enumerate(base)}; n = len(H)
    gens = []; elems = {0: ()} ; el = [pos[int(H[pos[0]][0])]]
    cur = {pos[0]: ()}
    for i in range(n):
        if i in cur: continue
        gens.append(i); new = {}
        for e, w in cur.items():
            p = H[e]; j = e
            for a in range(3):
                new[j] = w+(a,); j = pos[int(H[i][H[j]][0])]
        cur = new
        if len(cur) == n: break
    r = len(gens); E = np.array([cur[i] for i in range(n)]).reshape(n, r)
    om = np.exp(2j*np.pi/3)
    return [om**((E@np.array(ch)) % 3) for ch in itertools.product(range(3), repeat=r)] if r else [np.ones(1)]
def grids(A, nb):
    v = len(A); out = set()
    tris = [[tuple(sorted((int(a), int(b)))) for a in nb[x] for b in nb[x] if a < b and A[a, b]] for x in range(v)]
    for x in range(v):
        for (a, b), (e, f) in itertools.combinations(tris[x], 2):
            oth = lambda p, q: next(int(t) for t in np.intersect1d(nb[p], nb[q]) if t != x)
            q = [oth(a, e), oth(a, f), oth(b, e), oth(b, f)]
            if A[q[0], q[1]] and A[q[2], q[3]] and A[q[0], q[2]] and A[q[1], q[3]]: out.add(tuple(sorted([x, a, b, e, f]+q)))
    return sorted(out)


PRIME = 1000003


def rank_mod(M, p=PRIME):
    M = np.array(M, dtype=np.int64) % p
    r = 0
    for c0 in range(M.shape[1]):
        z = np.flatnonzero(M[r:, c0])
        if not len(z):
            continue
        q = r+z[0]
        if q != r:
            M[[r, q]] = M[[q, r]]
        M[r, c0:] = M[r, c0:]*pow(int(M[r, c0]), -1, p) % p
        t = M[r+1:, c0].copy()
        nz = np.flatnonzero(t)
        if len(nz):
            M[r+1+nz, c0:] = (M[r+1+nz, c0:]-t[nz, None]*M[r, c0:]) % p
        r += 1
        if r == M.shape[0]:
            break
    return r


class Graph:
    def __init__(self, n):
        self.n = n
        self.A, self.H = build(n)
        self.v, self.d = len(self.A), int(self.A[0].sum())
        self.S, self.idx, self.nb = squares(self.A)
        self.E = [(i, int(j)) for i in range(self.v) for j in self.nb[i] if i < j]
        self.ei = {e: i for i, e in enumerate(self.E)}
        self.tri = sorted({tuple(sorted((i, j, int(np.intersect1d(self.nb[i], self.nb[j])[0])))) for i, j in self.E})
        f, g = {22: (132, 110), 4: (4, 4)}[self.d]
        v, N = self.v, len(self.S)
        self.c0 = N+f*g+v+len(self.E)+1-v*(v+1)//2
        self.info, self.reps = {}, []
        for q, (x, y, u, w) in enumerate(self.S):
            if q in self.info:
                continue
            self.reps.append(q)
            for hi, h in enumerate(self.H):
                qq, sn = self.idx[self.move(h, (x, y))]
                self.info[qq] = (len(self.reps)-1, hi, sn)
        self.o, self.h, self.s = (np.array([self.info[q][j] for q in range(N)]) for j in range(3))

    def move(self, h, p):
        return tuple(sorted((int(h[p[0]]), int(h[p[1]]))))

    def edge(self, a, b):
        return self.ei[(a, b) if a < b else (b, a)]

    def value(self, a, b):
        return None if a == b or self.A[a, b] else self.idx[(a, b) if a < b else (b, a)]

    def edge_kernel(self):
        e = self.edge
        rows = [[e(a, b), e(b, c0), e(a, c0)] for a, b, c0 in self.tri]
        rows += [[e(x, u), e(u, y), e(y, w), e(w, x)] for x, y, u, w in self.S]
        i, j = [a for a, r in enumerate(rows) for _ in r], [t for r in rows for t in r]
        M = sp.csr_matrix((np.ones(len(i), np.int64), (i, j)), (len(rows), len(self.E)))
        return (M.T@M).toarray()

    def rotations(self):
        r, col, val = [], [], []
        for t, (a, b, c0) in enumerate(self.tri):
            w = {(a, b): 1, (b, a): -1, (b, c0): 1, (c0, b): -1, (c0, a): 1, (a, c0): -1}
            for (i, j), s in w.items():
                for l in self.nb[i]:
                    z = self.value(l, j)
                    if z and l < j:
                        r.append(z[0]), col.append(t), val.append(s*z[1])
                for l in self.nb[j]:
                    z = self.value(i, l)
                    if z and i < l:
                        r.append(z[0]), col.append(t), val.append(-s*z[1])
        M = sp.csr_matrix((val, (r, col)), (len(self.S), len(self.tri)))
        assert not (M.data % 2).any()
        M.data //= 2
        return M

    def blocks(self, sign):
        items = [(x, y) for x in range(self.v) for y in range(x+1, self.v) if sign > 0 or not self.A[x, y]]
        seen, reps = set(), []
        for p in items:
            if p not in seen:
                reps.append(p)
                seen.update(self.move(h, p) for h in self.H)
        ri, sq, vv = [], [], []
        for a, (x, y) in enumerate(reps):
            ent = [(1, int(i), y) for i in self.nb[x]]+[(-sign, x, int(i)) for i in self.nb[y]]
            ent += [(1, x, y)] if sign < 0 else []
            for w, i, j in ent:
                z = self.value(i, j)
                if z:
                    ri.append(a), sq.append(z[0]), vv.append(w*(z[1] if sign < 0 else 1))
        ri, sq, vv = map(np.array, (ri, sq, vv))
        for ch in characters(self.H):
            real = abs(ch.imag).max() < 1e-9
            if not real and next(t for t in ch.imag if abs(t) > 1e-6) < 0:
                continue
            M = np.zeros((len(reps), len(self.reps)), complex)
            w = vv*(self.s[sq] if sign < 0 else 1)
            np.add.at(M, (ri, self.o[sq]), w*ch[self.h[sq]])
            U, _ = nullspace(M.real if real else M)
            f = (self.s if sign < 0 else 1)*(ch.real if real else ch)[self.h]
            yield real, f, U

    def apply(self, F, basis):
        out = []
        for real, f, U in basis:
            P = sp.csr_matrix((f, (np.arange(len(self.S)), self.o)), (len(self.S), len(self.reps)))
            t = (sp.csr_matrix(F)@P)@U
            out += [t] if real else [t, t.conj()]
        return np.hstack(out)


def triangles(g, count):
    pick = np.random.default_rng(0).choice(len(g.tri), min(count, len(g.tri)), replace=False)
    return [g.tri[i] for i in pick]


def columns(g, cols):
    ent = [(a*g.v+i, *g.value(i, y)) for a, y in enumerate(cols) for i in range(g.v) if g.value(i, y)]
    i, j, w = zip(*ent)
    return sp.csr_matrix((w, (i, j)), (len(cols)*g.v, len(g.S)), dtype=np.int64)


def dimensions(g):
    basis = list(g.blocks(-1))
    m = sum(U.shape[1]*(1 if real else 2) for real, _, U in basis)
    k = int((np.linalg.eigvalsh(g.edge_kernel().astype(float)) < 1e-7).sum())
    R = g.rotations()
    r = rk(R.toarray().astype(float))
    print(f"G{g.n} m={m} k={k} rotations={r} p={m+k-g.c0} hidden without observation={m-r}")
    for name, size in (("x", 1), ("xy", 2), ("triangle", 3)):
        out = set()
        for t in triangles(g, 6):
            F = columns(g, t[:size])
            loss = rk(g.apply(F, basis))-rk((F@R).toarray().astype(float))
            out.add((loss, m-r-loss))
        print(f"  {name}: (loss, hidden) {sorted(out)}")


def certificate(g):
    k = len(g.E)-rank_mod(g.edge_kernel())
    R, d, v = g.rotations(), g.d, g.v
    caps = np.cumsum([v-d-2, v-2*d+1-1, v-3*d+3-1])
    out = []
    for size in (1, 2, 3):
        r = max(rank_mod((columns(g, t[:size])@R).toarray()) for t in triangles(g, 12))
        out.append(int(g.c0-k-len(g.tri)-caps[size-1]+r))
    print(f"G{g.n} k<={k} hidden classes at least {out} for one, two, three columns")


def periods(g, automorphisms):
    basis = list(g.blocks(1))
    dim = sum(U.shape[1]*(1 if real else 2) for real, _, U in basis)
    gr = grids(g.A, g.nb)
    i, j = [], []
    for a, s in enumerate(gr):
        i += [a]*9
        j += list({g.value(x, y)[0] for x, y in itertools.combinations(s, 2) if g.value(x, y)})
    F = sp.csr_matrix((np.ones(len(i)), (i, j)), (len(gr), len(g.S)))
    K = np.zeros((g.v+len(g.tri), len(g.E)))
    for (a, b), t in g.ei.items():
        K[a, t] = K[b, t] = 1
    for a, (x, y, z) in enumerate(g.tri):
        K[g.v+a, [g.edge(x, y), g.edge(y, z), g.edge(x, z)]] = 1
    w, U = np.linalg.eigh(K.T@K)
    e = g.edge
    q = [t for x, y, u, z in g.S for t in (e(x, u), e(u, y), e(y, z), e(z, x))]
    side = sp.csr_matrix((np.ones(len(q)), (np.repeat(np.arange(len(g.S)), 4), q)), (len(g.S), len(g.E)))
    shifts = side@U[:, w < 1e-8]
    s = rk(shifts)
    r = rk(g.apply(F, basis))
    out = f"G{g.n} grids={len(gr)} p={dim-s-1} grid rank={r} undetected by grids={dim-s-r}"
    if automorphisms:
        import igraph
        group = igraph.Graph.Adjacency(g.A.tolist(), mode="undirected").automorphism_group()
        gens, one = [tuple(p) for p in group], tuple(range(g.v))
        full, front = {one}, [one]
        while front:
            front = list({tuple(q[i] for i in p) for p in front for q in gens}-full)
            full.update(front)
        extra = []
        for p in full:
            if p != one and p <= tuple(np.argsort(p)):
                row = np.zeros(len(g.S))
                for a in range(g.v):
                    z = g.value(a, p[a])
                    if z:
                        row[z[0]] += 1
                extra.append(row)
        T = np.vstack([F.toarray(), np.array(extra)])
        out += f" automorphisms={len(full)} undetected by both={dim-s-rk(g.apply(T, basis))+rk(T@shifts)}"
    print(out)


def walks(g):
    e, d, N = g.edge, g.d, len(g.E)
    i, j = [], []
    for x, y, u, w in g.S:
        for a, b in ((e(x, u), e(y, w)), (e(u, y), e(w, x))):
            i += [a, b]
            j += [b, a]
    H = sp.csr_matrix((np.ones(len(i)), (i, j)), (N, N))
    K = np.zeros((g.v+len(g.tri), N))
    for (a, b), t in g.ei.items():
        K[a, t] = K[b, t] = 1
    for a, (x, y, z) in enumerate(g.tri):
        K[g.v+a, [e(x, y), e(y, z), e(x, z)]] = 1
    w, U = np.linalg.eigh(K.T@K)
    P = [U[:, w < 1e-8]]
    s = np.linalg.eigvalsh(P[0].T@(H@P[0]))
    out = []
    for deg in range(1, 4):
        P.append(H@P[-1]/(d-2))
        M = np.array([[(a*b).sum() for b in P] for a in P])
        v = (-(d-3)/(d-2))**np.arange(deg+1)
        out.append(float(round(1/(v@np.linalg.solve(M+1e-11*np.trace(M)*np.eye(deg+1), v)), 3)))
    two = (H@H).toarray()-(d-2)*np.eye(N)
    three = two@H-(d-3)*H.toarray()
    c2, c3 = (d-2)*(d-3), (d-2)*(d-3)**2
    nu = [((X**2).sum()/N-c*c/N)/c for X, c in ((two, c2), (three, c3))]
    print(f"G{g.n} least eigenvalue on thin weights {s[0]:.3f} against {-(d-3)}, kernel bounds {out}, concentration {nu[0]:.2f} {nu[1]:.2f}")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("graph", type=int, choices=range(9))
    a.add_argument("test", choices=["dimensions", "certificate", "periods", "walks"])
    a.add_argument("--automorphisms", action="store_true")
    o = a.parse_args()
    t0 = time.time()
    g = Graph(o.graph)
    {"dimensions": dimensions, "certificate": certificate, "walks": walks}.get(o.test, lambda g: periods(g, o.automorphisms))(g)
    print(f"  {time.time()-t0:.0f}s", flush=True)
