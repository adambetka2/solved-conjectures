import itertools
import sys

import numpy as np
import scipy.sparse as sp

TOL = 1e-8
gap = {"zero": 0.0, "nonzero": np.inf}


def svd_split(M):
    rows, cols = M.shape
    if cols == 0:
        return np.zeros((rows, 0), complex), np.zeros((0, 0), complex)
    if rows == 0:
        return np.zeros((0, 0), complex), np.eye(cols, dtype=complex)
    U, s, Vh = np.linalg.svd(M, full_matrices=True)
    scale = max(1.0, s[0])
    r = int((s > TOL * scale).sum())
    if r < len(s):
        gap["zero"] = max(gap["zero"], s[r] / scale)
    if r > 0:
        gap["nonzero"] = min(gap["nonzero"], s[r - 1] / scale)
    return U[:, :r], Vh[r:].conj().T


def image(M):
    return svd_split(M)[0]


def null(M):
    return svd_split(M)[1]


def golay():
    B = [[1, 1, 1, 1, 1], [0, 1, 2, 2, 1], [1, 0, 1, 2, 2], [2, 1, 0, 1, 2], [2, 2, 1, 0, 1], [1, 2, 2, 1, 0]]
    cols = [tuple(r) for r in B] + [tuple(int(i == j) for j in range(5)) for i in range(5)]
    S = set()
    for c in cols:
        S.add(c)
        S.add(tuple((-a) % 3 for a in c))
    return 5, sorted(S)


def grid():
    return 2, [(1, 0), (2, 0), (0, 1), (0, 2)]


def group(n):
    pts = list(itertools.product(range(3), repeat=n))
    idx = {p: i for i, p in enumerate(pts)}
    arr = np.array(pts)
    v = len(pts)
    weights = 3 ** np.arange(n - 1, -1, -1)
    add = ((arr[:, None, :] + arr[None, :, :]) % 3) @ weights
    neg = ((-arr) % 3) @ weights
    return pts, idx, arr, add, neg


def adjacency(v, add, S):
    A = np.zeros((v, v), dtype=np.int64)
    for x in range(v):
        for s in S:
            A[x, add[x, s]] = 1
    return A


def check_srg(A, k):
    v = len(A)
    J = np.ones((v, v), dtype=np.int64)
    I = np.eye(v, dtype=np.int64)
    assert (A == A.T).all() and A.diagonal().sum() == 0
    assert (A @ A == (k - 2) * I - A + 2 * J).all()


def fourier(n, Spts):
    pts, idx, arr, add, neg = group(n)
    v = len(pts)
    S = [idx[s] for s in Spts]
    k = len(S)
    A = adjacency(v, add, S)
    check_srg(A, k)
    inS = np.zeros(v, bool)
    inS[S] = True
    non = [d for d in range(v) if d != 0 and not inS[d]]
    sub = lambda d, s: add[d, neg[s]]
    pairs = {}
    for d in non:
        com = [a for a in S if inS[sub(d, a)]]
        assert len(com) == 2 and sub(d, com[0]) == com[1]
        pairs[d] = tuple(com)
    I = np.eye(v, dtype=complex)
    omega = np.exp(2j * np.pi / 3)
    tot = dict(D=0, Z=0, W=0, m=0, k=0, s=0, comm=0, b=0, out=0, ker=0, rest=0)
    spec = []
    tspec = []
    for c in arr:
        chi = omega ** ((arr @ c) % 3)
        Tr = np.zeros((v, v), complex)
        LA = np.zeros((v, v), complex)
        RA = np.zeros((v, v), complex)
        P = np.zeros((v, v), complex)
        for d in range(v):
            Tr[d, neg[d]] = chi[d]
            for s in S:
                LA[d, sub(d, s)] += chi[s]
                RA[d, sub(d, s)] += 1
        for d, (a, b) in pairs.items():
            P[d, d] += 0.25
            P[d, neg[d]] += chi[d] / 4
            P[d, sub(b, a)] -= chi[a] / 4
            P[d, sub(a, b)] -= chi[b] / 4
        assert np.allclose(P @ P, P) and np.allclose(P, P.conj().T)
        assert np.allclose(Tr @ Tr, I) and np.allclose(LA @ RA, RA @ LA)
        L = LA + RA + I
        C = LA - RA
        ND = image(P)
        NZ = null(np.vstack([I - Tr, I[non]]))
        NW = null(np.vstack([I + Tr, I[~inS]]))
        assert np.allclose(Tr @ ND, ND)
        LD = L @ ND
        BW = P @ C @ NW
        eq = [(RA @ ND)[S]]
        for d, (a, b) in pairs.items():
            eq.append((LD[d] - chi[a] * LD[sub(b, a)])[None, :])
            eq.append((LD[d] - chi[b] * LD[sub(a, b)])[None, :])
        bal = ND @ null(np.vstack(eq))
        out = image(BW)
        K = image(np.hstack([bal, out]))
        comp = ND @ null((ND.conj().T @ K).conj().T)
        tot["D"] += ND.shape[1]
        tot["Z"] += NZ.shape[1]
        tot["W"] += NW.shape[1]
        tot["m"] += null(LD).shape[1]
        tot["k"] += null(L @ NZ).shape[1]
        tot["s"] += null(BW).shape[1]
        tot["comm"] += null(C @ NW).shape[1]
        tot["b"] += bal.shape[1]
        tot["out"] += out.shape[1]
        tot["ker"] += K.shape[1]
        tot["rest"] += comp.shape[1]
        if comp.shape[1]:
            H = comp.conj().T @ L @ comp
            spec.extend(np.linalg.eigvalsh((H + H.conj().T) / 2))
            leak = np.linalg.norm(P @ L @ comp - comp @ H)
            tot["leak"] = max(tot.get("leak", 0.0), leak)
        HT = ND.conj().T @ L @ ND
        tspec.extend(np.linalg.eigvalsh((HT + HT.conj().T) / 2))
    return v, k, A, tot, np.array(spec), np.array(tspec)


def grids(n, Spts):
    pts, idx, arr, add, neg = group(n)
    v = len(pts)
    S = [idx[s] for s in Spts]
    inS = np.zeros(v, bool)
    inS[S] = True
    non = [d for d in range(v) if d != 0 and not inS[d]]
    far = np.zeros(v, bool)
    far[non] = True
    sub = lambda d, s: add[d, neg[s]]
    pairs = {d: tuple(a for a in S if inS[sub(d, a)]) for d in non}
    lines = sorted({frozenset([s, neg[s]]) for s in S}, key=sorted)
    reps = [min(l) for l in lines]
    I = np.eye(v, dtype=complex)
    omega = np.exp(2j * np.pi / 3)
    tot = dict(dual=0, tests=0, grid=0, commuting=0, thin=0, shifts=0, reflections=0)
    kinds = {}
    for c in arr:
        chi = omega ** ((arr @ c) % 3)
        theta = int(round(sum(chi[s] for s in S).real))
        Tr = np.zeros((v, v), complex)
        LA = np.zeros((v, v), complex)
        RA = np.zeros((v, v), complex)
        P = np.zeros((v, v), complex)
        for d in range(v):
            Tr[d, neg[d]] = chi[d]
            for s in S:
                LA[d, sub(d, s)] += chi[s]
                RA[d, sub(d, s)] += 1
        for d, (a, b) in pairs.items():
            P[d, d] += 0.25
            P[d, neg[d]] += chi[d] / 4
            P[d, sub(b, a)] -= chi[a] / 4
            P[d, sub(a, b)] -= chi[b] / 4
        L = LA + RA + I
        NS = null(I - Tr)
        NZ = null(np.vstack([I - Tr, I[non]]))
        R = NS @ null(L @ NS)
        dual = NS @ null(np.vstack([P @ NS, R.conj().T @ NS]))
        gens = [L @ NZ]
        if not c.any():
            gens.append(np.ones((v, 1), complex))
        tests = image(np.hstack(gens))
        assert np.allclose(dual @ (dual.conj().T @ tests), tests)
        closed = dual @ null(dual[~far])
        if c.any():
            f = chi.conj().reshape(-1, 1)
            assert np.allclose(dual @ (dual.conj().T @ f), f, atol=1e-8)
            tot["reflections"] += image(np.hstack([tests, f])).shape[1] - tests.shape[1]
        assert np.allclose((LA - RA) @ closed, 0)
        thin = NZ @ null((L @ NZ)[~far])
        count = 0
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                if abs(chi[reps[i]] - 1) < 1e-9 and abs(chi[reps[j]] - 1) < 1e-9:
                    count += 1
        tot["grid"] += count
        tot["dual"] += dual.shape[1]
        tot["tests"] += tests.shape[1]
        tot["commuting"] += closed.shape[1]
        tot["thin"] += thin.shape[1]
        tot["shifts"] += image(L @ thin).shape[1] if thin.shape[1] else 0
        k = kinds.setdefault(theta, [0, 0, 0])
        k[0] += 1
        k[1] += dual.shape[1] - tests.shape[1]
        k[2] += count
    return tot, kinds


def nullity(M):
    G = (M.T @ M).toarray()
    w = np.linalg.eigvalsh(G)
    scale = max(1.0, w[-1])
    z = int((w < TOL * scale).sum())
    lo = w[z - 1] / scale if z else 0.0
    hi = w[z] / scale if z < len(w) else np.inf
    return z, lo, hi


def dense(A, big):
    v = len(A)
    nb = [np.flatnonzero(A[i]) for i in range(v)]
    com = {}
    for i in range(v):
        for j in range(v):
            if i != j and not A[i, j]:
                c = np.flatnonzero(A[i] & A[j])
                assert len(c) == 2
                com[i, j] = (int(c[0]), int(c[1]))
    at = lambda i, j: i * v + j

    def columns(cols):
        r, c, x = [], [], []
        for n, col in enumerate(cols):
            for (i, j), val in col:
                r.append(at(i, j))
                c.append(n)
                x.append(val)
        return sp.csr_matrix((x, (r, c)), shape=(v * v, len(cols)))

    seen = set()
    dcols = []
    for (i, j), (u, w) in com.items():
        key = frozenset([frozenset([i, j]), frozenset([u, w])])
        if key in seen:
            continue
        seen.add(key)
        dcols.append([((i, j), 1.0), ((j, i), 1.0), ((u, w), -1.0), ((w, u), -1.0)])
    edges = [(i, int(j)) for i in range(v) for j in nb[i] if i < j]
    ED = columns(dcols)
    EZ = columns([[((i, i), 1.0)] for i in range(v)] + [[((i, j), 1.0), ((j, i), 1.0)] for i, j in edges])
    EW = columns([[((i, j), 1.0), ((j, i), -1.0)] for i, j in edges])
    As = sp.csr_matrix(A.astype(float))
    Iv = sp.identity(v, format="csr")
    left = sp.kron(As, Iv, format="csr")
    right = sp.kron(Iv, As, format="csr")
    Lop = left + right + sp.identity(v * v, format="csr")
    Cop = left - right
    r, c, x = [], [], []
    for (i, j), (u, w) in com.items():
        for (p, q), val in [((i, j), 0.25), ((j, i), 0.25), ((u, w), -0.25), ((w, u), -0.25)]:
            r.append(at(i, j))
            c.append(at(p, q))
            x.append(val)
    Pop = sp.csr_matrix((x, (r, c)), shape=(v * v, v * v))
    res = {"D": ED.shape[1], "Z": EZ.shape[1], "W": EW.shape[1]}
    res["k"] = nullity(Lop @ EZ)
    res["s"] = nullity(Pop @ Cop @ EW)
    res["comm"] = nullity(Cop @ EW)
    if big:
        LD = (Lop @ ED).tocsr()
        res["m"] = nullity(LD)
        XA = (right @ ED).tocsr()
        erows = [at(i, j) for i in range(v) for j in nb[i]]
        first = [at(i, j) for (i, j) in com]
        second = [at(u, w) for (u, w) in com.values()]
        third = [at(w, u) for (u, w) in com.values()]
        res["b"] = nullity(sp.vstack([XA[erows], LD[first] - LD[second], LD[first] - LD[third]]).tocsr())
    return res


def report(name, n, Spts, big):
    v, k, A, tot, spec, tspec = fourier(n, Spts)
    eig = np.linalg.eigvalsh(A.astype(float))
    r = int(round(eig[-2]))
    f = int((np.abs(eig - r) < 1e-6).sum())
    g = int((np.abs(eig + r + 1) < 1e-6).sum())
    e = v * k // 2
    t = v * k // 6
    dimD = v * (v - k - 1) // 4
    c0 = dimD + f * g + v + e + 1 - v * (v + 1) // 2
    rho = 2 * r + 1
    print(f"== {name}: srg({v},{k},1,2), eigenvalues {r}^{f}, {-r-1}^{g}")
    print(f"   edges {e}, triangles {t}, dim D {tot['D']} (formula {dimD}), dim Z {tot['Z']} ({v+e}), dim skew {tot['W']} ({e})")
    print(f"   m = {tot['m']}, k = {tot['k']}, s = {tot['s']}, skew edge commutant = {tot['comm']}, b = {tot['b']}")
    print(f"   generic count c0 = {c0}; m + k - c0 = {tot['m'] + tot['k'] - c0}")
    print(f"   b - (m - t - k + s) = {tot['b'] - (tot['m'] - t - tot['k'] + tot['s'])}")
    print(f"   dim outputs = {tot['out']} (e - s = {e - tot['s']}), dim(balanced + outputs) = {tot['ker']}, complement in D = {tot['rest']}")
    print(f"   b / dim D = {tot['b'] / dimD:.4f}, complement / dim D = {tot['rest'] / dimD:.4f}")
    if len(spec):
        zero = int((np.abs(spec) < 1e-7).sum())
        print(f"   compression of PLP to complement: {len(spec)} eigenvalues, {zero} zero, range [{spec.min():.4f}, {spec.max():.4f}], bound {rho}, invariance defect {tot.get('leak', 0):.2e}")
        print(f"   tr = {spec.sum():.3f}, tr2 = {(spec**2).sum():.3f}, tr3 = {(spec**3).sum():.3f}, tr4 = {(spec**4).sum():.3f}")
        nz = spec[np.abs(spec) >= 1e-7]
        print(f"   rank {len(nz)}; second moment bound tr2/rho^2 = {(nz**2).sum() / rho**2:.1f} ({(nz**2).sum() / rho**2 / len(nz):.3f} of rank)")
        vals, counts = np.unique(np.round(nz, 6), return_counts=True)
        print(f"   distinct nonzero eigenvalues: {len(vals)}")
        if len(vals) <= 40:
            print("   " + ", ".join(f"{a:g}^{b}" for a, b in zip(vals, counts)))
        hist, edges_ = np.histogram(nz / rho, bins=14, range=(-1, 1))
        print("   histogram of eigenvalue/bound in 14 bins on [-1,1]: " + " ".join(map(str, hist)))
    tz = int((np.abs(tspec) < 1e-7).sum())
    print(f"   PLP on D: {len(tspec)} eigenvalues, kernel {tz}, range [{tspec.min():.4f}, {tspec.max():.4f}]")
    d = dense(A, big)
    line = ", ".join(f"{key} = {val[0]} (gap {val[1]:.1e} | {val[2]:.1e})" if isinstance(val, tuple) else f"{key} = {val}" for key, val in d.items())
    print(f"   direct check: {line}")
    for key, val in d.items():
        got = val[0] if isinstance(val, tuple) else val
        assert got == tot[key], (key, got, tot[key])
    print(f"   singular value gap in the block computation: zero side {gap['zero']:.1e}, nonzero side {gap['nonzero']:.1e}")
    print()


def rook(n):
    pts = list(itertools.product(range(n), repeat=2))
    A = np.zeros((n * n, n * n), dtype=np.int64)
    for a, p in enumerate(pts):
        for b, q in enumerate(pts):
            if p != q and (p[0] == q[0] or p[1] == q[1]):
                A[a, b] = 1
    return A


def clebsch():
    pts = list(itertools.product(range(2), repeat=4))
    S = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)]
    idx = {p: i for i, p in enumerate(pts)}
    A = np.zeros((16, 16), dtype=np.int64)
    for p in pts:
        for s in S:
            A[idx[p], idx[tuple((a + b) % 2 for a, b in zip(p, s))]] = 1
    return A


def golay_octads():
    B = [
        "110111000101", "101110001011", "011100010111", "111000101101", "110001011011", "100010110111",
        "000101101111", "001011011101", "010110111001", "101101110001", "011011100011", "111111111110",
    ]
    G = np.array([[int(i == j) for j in range(12)] + [int(c) for c in B[i]] for i in range(12)], dtype=np.int64)
    words = set()
    for bits in itertools.product(range(2), repeat=12):
        w = (np.array(bits) @ G) % 2
        if w.sum() == 8:
            words.add(tuple(np.flatnonzero(w)))
    return words


def gewirtz():
    octads = golay_octads()
    assert len(octads) == 759
    blocks = [frozenset(o) - {0, 1} for o in octads if 0 in o and 1 in o]
    assert len(blocks) == 77
    V = [b for b in blocks if 2 not in b]
    assert len(V) == 56
    A = np.zeros((56, 56), dtype=np.int64)
    for i, b in enumerate(V):
        for j, c in enumerate(V):
            if i != j and not (b & c):
                A[i, j] = 1
    return A


def parameters(A):
    v = len(A)
    k = int(A[0].sum())
    A2 = A @ A
    lam = {int(A2[i, j]) for i in range(v) for j in range(v) if A[i, j]}
    mu = {int(A2[i, j]) for i in range(v) for j in range(v) if i != j and not A[i, j]}
    assert len(lam) == 1 and mu == {2}, (lam, mu)
    return v, k, lam.pop()


def study(name, A):
    v, k, lam = parameters(A)
    com = {}
    for i in range(v):
        for j in range(v):
            if i != j and not A[i, j]:
                c = np.flatnonzero(A[i] & A[j])
                com[i, j] = (int(c[0]), int(c[1]))
                if A[c[0], c[1]]:
                    print(f"== {name}: srg({v},{k},{lam},2), common neighbours can be adjacent, skipped")
                    return None
    w, U = np.linalg.eigh(A.astype(float))
    vals = sorted({int(round(x)) for x in w})
    s_, r_ = vals[0], vals[1]
    Ur = U[:, np.abs(w - r_) < 1e-6]
    Us = U[:, np.abs(w - s_) < 1e-6]
    f, g = Ur.shape[1], Us.shape[1]
    at = lambda i, j: i * v + j

    def columns(cols):
        M = np.zeros((v * v, len(cols)))
        for n, col in enumerate(cols):
            for (i, j), val in col:
                M[at(i, j), n] = val
        return M

    seen = set()
    dcols = []
    for (i, j), (a, b) in com.items():
        key = frozenset([frozenset([i, j]), frozenset([a, b])])
        if key not in seen:
            seen.add(key)
            dcols.append([((i, j), 1.0), ((j, i), 1.0), ((a, b), -1.0), ((b, a), -1.0)])
    edges = [(i, j) for i in range(v) for j in range(i + 1, v) if A[i, j]]
    pairs = [(i, j) for i in range(v) for j in range(i, v)]
    ED = columns(dcols)
    EZ = columns([[((i, i), 1.0)] for i in range(v)] + [[((i, j), 1.0), ((j, i), 1.0)] for i, j in edges])
    ES = columns([[((i, j), 1.0), ((j, i), 1.0)] if i != j else [((i, i), 1.0)] for i, j in pairs])
    Af = A.astype(float)
    I = np.eye(v)
    L = np.kron(Af, I) + np.kron(I, Af) - (lam - 2) * np.eye(v * v)
    R = np.zeros((v * v, f * g))
    n = 0
    for a in range(f):
        for b in range(g):
            R[:, n] = (np.outer(Ur[:, a], Us[:, b]) + np.outer(Us[:, b], Ur[:, a])).ravel()
            n += 1
    m = null(L @ ED).shape[1]
    ke = null(L @ EZ).shape[1]
    tests = image(np.hstack([L @ EZ, np.ones((v * v, 1))]))
    dual = image(ES @ null(np.hstack([ED, R]).T @ ES))
    assert np.allclose(dual @ (dual.T @ tests), tests, atol=1e-7)
    c0 = ED.shape[1] + f * g + EZ.shape[1] + 1 - ES.shape[1]
    p = dual.shape[1] - tests.shape[1]
    print(f"== {name}: srg({v},{k},{lam},2), eigenvalues {r_}^{f}, {s_}^{g}")
    print(f"   dim D {ED.shape[1]}, count c0 {c0}, m {m}, k {ke}, dual {dual.shape[1]}, tests {tests.shape[1]}, quotient p {p}, m + k - c0 {m + ke - c0}")
    return dict(v=v, k=k, lam=lam, A=A, com=com, tests=tests, dual=dual, p=p, r=r_, s=s_, Ur=Ur, Us=Us)


def closure(A, com, seed):
    S = set(seed)
    grew = True
    while grew:
        grew = False
        for x in list(S):
            for y in list(S):
                if x < y and not A[x, y]:
                    for z in com[x, y]:
                        if z not in S:
                            S.add(z)
                            grew = True
    return frozenset(S)


def flats(info, size):
    A, com, v = info["A"], info["com"], info["v"]
    found = set()
    for seed in itertools.combinations(range(v), size):
        S = closure(A, com, seed)
        if len(S) == v or S in found:
            continue
        psi = np.zeros(v)
        psi[list(S)] = 1
        h = A @ psi
        inside = {int(h[i]) for i in S}
        outside = {int(h[i]) for i in range(v) if i not in S}
        if len(inside) == 1 and len(outside) == 1:
            theta = inside.pop() - outside.pop()
            if theta in (info["r"], info["s"]):
                found.add(S)
    return found


def automorphisms(A):
    import igraph

    v = len(A)
    gens = [tuple(q) for q in igraph.Graph.Adjacency(A.tolist(), mode="undirected").automorphism_group()]
    ident = tuple(range(v))
    seen = {ident}
    frontier = [ident]
    while frontier:
        nxt = []
        for q in frontier:
            for g in gens:
                r = tuple(g[i] for i in q)
                if r not in seen:
                    seen.add(r)
                    nxt.append(r)
        frontier = nxt
    return seen


def involution_rank(info):
    v, dual, tests = info["v"], info["dual"], info["tests"]
    cols = []
    for q in automorphisms(info["A"]):
        if all(q[q[i]] == i for i in range(v)) and any(q[i] != i for i in range(v)):
            M = np.zeros((v, v))
            M[np.arange(v), list(q)] = 1
            x = M.ravel()
            if np.linalg.norm(dual @ (dual.T @ x) - x) < 1e-7:
                cols.append(x)
    if not cols:
        return 0, 0
    return len(cols), image(np.hstack([tests, np.array(cols).T])).shape[1] - tests.shape[1]


def flat_rank(info, sets):
    v = info["v"]
    cols = []
    for S in sets:
        psi = np.zeros(v)
        psi[list(S)] = 1
        cols.append(np.outer(psi, psi).ravel())
    if not cols:
        return 0
    M = np.array(cols).T
    inside = np.allclose(info["dual"] @ (info["dual"].T @ M), M, atol=1e-7)
    return image(np.hstack([info["tests"], M])).shape[1] - info["tests"].shape[1], inside


if __name__ == "__main__":
    if "--squares" in sys.argv:
        for name, A in [("rook 3", rook(3)), ("rook 4", rook(4)), ("rook 5", rook(5)), ("rook 6", rook(6)),
                        ("Clebsch", clebsch()), ("Gewirtz", gewirtz())]:
            info = study(name, A)
            if info is None:
                continue
            sets = set()
            for size in (1, 2, 3):
                sets |= flats(info, size)
            sizes = sorted({len(S) for S in sets})
            print(f"   closed regular sets from seeds of at most three vertices: {len(sets)}, sizes {sizes}, rank modulo tests and containment in the dual: {flat_rank(info, sets)}")
            if "--involutions" in sys.argv and info["v"] != 25 and info["v"] != 36:
                count, rank = involution_rank(info)
                print(f"   involutive automorphisms with permutation matrix in the dual: {count}, rank modulo tests {rank}")
        sys.exit()
    if "--grids" in sys.argv:
        for name, (n, Spts) in [("K3 x K3", grid()), ("Berlekamp-van Lint-Seidel", golay())]:
            t, kinds = grids(n, Spts)
            print(f"== {name}")
            print(f"   dual of opposed + mixed: {t['dual']}, tests L(Z) + J: {t['tests']}, quotient {t['dual'] - t['tests']}")
            print(f"   grids {t['grid']}; commuting equal-diagonal nonedge matrices {t['commuting']}, thin {t['thin']}, edge shifts {t['shifts']}")
            print(f"   reflection classes outside tests, one tested per nontrivial character: {t['reflections']}")
            for theta in sorted(kinds, reverse=True):
                k = kinds[theta]
                print(f"   characters with adjacency eigenvalue {theta}: {k[0]}, quotient {k[1]}, grid classes {k[2]}")
            print(f"   singular value gap: zero side {gap['zero']:.1e}, nonzero side {gap['nonzero']:.1e}")
        sys.exit()
    big = "--big" in sys.argv
    report("K3 x K3", *grid(), True)
    if "--small" not in sys.argv:
        report("Berlekamp-van Lint-Seidel", *golay(), big)
