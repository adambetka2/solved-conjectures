import argparse
import heapq
import itertools
import os
import sys
import time
from fractions import Fraction

import igraph

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import subgraph_counts as sc

V, K = 99, 14


def canon_map(n, edges, colors=None):
    g = igraph.Graph(n=n, edges=list(edges))
    perm = g.canonical_permutation() if colors is None else g.canonical_permutation(color=colors)
    lab = [0] * n
    for i, p in enumerate(perm):
        lab[p] = i
    key = (n, tuple(sorted(tuple(sorted((lab[a], lab[b]))) for a, b in edges)))
    return key, lab


def aut_count(key):
    return igraph.Graph(n=key[0], edges=list(key[1])).count_automorphisms()


def back_masks(key):
    n, edges = key
    m = [0] * n
    for a, b in edges:
        m[b] |= 1 << a
    return m


def equation(key, sub):
    n, edges = key
    adj = sc.adjacency(n, edges)
    need = sum(1 << a for a in sub)
    terms = []
    for mask in range(1 << n):
        if mask & need != need:
            continue
        nbrs = [i for i in range(n) if (mask >> i) & 1]
        if not sc.admissible_extension(adj, nbrs):
            continue
        ext = list(edges) + [(a, n) for a in nbrs]
        ck, lab = canon_map(n + 1, ext)
        terms.append((mask, ck, lab))
    return terms, sc.target(V, K, n, adj, sub)


def defining(key, prefer):
    n1, edges = key
    adj = sc.adjacency(n1, edges)
    cands = [x for x in range(n1) if len(adj[x]) <= 2]
    if not cands:
        return None
    best = None
    for x in sorted(cands, key=lambda z: -len(adj[z])):
        rest = [i for i in range(n1) if i != x]
        pos = {old: new for new, old in enumerate(rest)}
        sub_edges = [(pos[a], pos[b]) for a, b in edges if a != x and b != x]
        gk, lab = canon_map(n1 - 1, sub_edges)
        sub = tuple(sorted(lab[pos[a]] for a in adj[x]))
        if prefer == "first":
            return gk, sub
        terms, _ = equation(gk, sub)
        score = (len(terms), -len(sub))
        if best is None or score < best[0]:
            best = (score, gk, sub)
    return best[1], best[2]


def lp_certificate(levels):
    import flint
    value, cores, constraints = sc.triangular(levels, V, K, 0, 1)
    c0, basis = sc.solve_cores(cores, constraints)
    d = len(basis)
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
    inv = {i: key for key, i in index.items()}
    ti = index[sc.prism_key()]
    hi = sc.reduced_lp(x0, bas, ti, -1.0)
    const, terms = sc.certificate(x0, bas, inv, ti, hi, -1.0)
    const = Fraction(int(const.p), int(const.q))
    terms = [(key, Fraction(int(c.p), int(c.q))) for key, c in terms]
    return const, terms


def eliminate(levels, target, prefer):
    core = set()
    resid = dict(target)
    used = {}
    eqcache = {}
    nmax = len(levels) - 1
    for n in range(nmax, 0, -1):
        heap = [(len(key[1]), key) for key in resid if key[0] == n and resid[key] != 0]
        heapq.heapify(heap)
        while heap:
            _, key = heapq.heappop(heap)
            c = resid.get(key, 0)
            if c == 0 or key in core:
                continue
            d = defining(key, prefer)
            if d is None:
                core.add(key)
                continue
            gk, sub = d
            if (gk, sub) not in eqcache:
                eqcache[(gk, sub)] = equation(gk, sub)
            terms, t = eqcache[(gk, sub)]
            used[(gk, sub)] = used.get((gk, sub), 0) + c
            for mask, ck, lab in terms:
                new = resid.get(ck, 0) - c
                resid[ck] = new
                if ck != key and new != 0:
                    heapq.heappush(heap, (len(ck[1]), ck))
            resid[gk] = resid.get(gk, 0) + c * t
            if resid.get(key, 0) != 0:
                raise RuntimeError("elimination did not remove the class")
    rest = {key: c for key, c in resid.items() if c != 0}
    return used, eqcache, rest


def build_target(levels):
    const, terms = lp_certificate(levels)
    pk = sc.prism_key()
    target = {pk: Fraction(1, aut_count(pk))}
    for key, c in terms:
        target[key] = target.get(key, 0) + c / aut_count(key)
    target[(0, ())] = target.get((0, ()), 0) - const
    return const, terms, target


def cmd_size(args):
    t0 = time.time()
    levels = sc.enumerate_levels(args.levels, K)
    const, terms, target = build_target(levels)
    print("bound", const, "graphs in the inequality", len(terms), "time", round(time.time() - t0, 1), flush=True)
    used, eqcache, rest = eliminate(levels, target, args.prefer)
    print("residual classes", len(rest), "time", round(time.time() - t0, 1))
    used = {k: c for k, c in used.items() if c != 0}
    nterms = sum(len(eqcache[k][0]) for k in used)
    den = 1
    for c in used.values():
        den = den * c.denominator // __import__("math").gcd(den, c.denominator)
    big = max(abs(c.numerator * (den // c.denominator)) for c in used.values())
    by = {}
    for (gk, sub) in used:
        by[(gk[0], len(sub))] = by.get((gk[0], len(sub)), 0) + 1
    print("equations", len(used), "terms", nterms, "common denominator", den, "largest multiplier digits", len(str(big)))
    print("equations by (vertices, size of S)", sorted(by.items()))
    classes = set()
    for k in used:
        classes.add(k[0])
        for mask, ck, lab in eqcache[k][0]:
            classes.add(ck)
    print("classes touched", len(classes))


def cmd_show(args):
    levels = sc.enumerate_levels(args.levels, K)
    const, terms, target = build_target(levels)
    used, eqcache, rest = eliminate(levels, target, args.prefer)
    used = {k: c for k, c in used.items() if c != 0}
    ids = {}
    def cid(key):
        if key not in ids:
            ids[key] = len(ids)
        return ids[key]
    for key in sorted(target, key=lambda z: (z[0], len(z[1]))):
        cid(key)
    for (gk, sub) in sorted(used, key=lambda z: (z[0][0], len(z[0][1]), z[1])):
        tm, t = eqcache[(gk, sub)]
        print("eq", cid(gk), back_masks(gk), "S", sub, "t", t, "mult", used[(gk, sub)],
              "terms", [(mask, cid(ck)) for mask, ck, lab in tm])
    for key, i in ids.items():
        print("class", i, key[0], back_masks(key), "aut", aut_count(key), "target", target.get(key, 0))


PRISM = [0, 1, 3, 1, 10, 28]


def mask_edges(masks):
    return [(a, b) for b, m in enumerate(masks) for a in range(b) if (m >> a) & 1]


def representative(key):
    n = key[0]
    if key == sc.prism_key():
        k2, lab = canon_map(n, mask_edges(PRISM))
        if k2 != key:
            raise RuntimeError("the chosen prism is not a prism")
        tau = [0] * n
        for a in range(n):
            tau[lab[a]] = a
        return list(PRISM), tau
    return back_masks(key), list(range(n))


def nb(masks, i, j):
    if i < j:
        return (masks[j] >> i) & 1
    if j < i:
        return (masks[i] >> j) & 1
    return 0


def is_bad(masks):
    n = len(masks)
    for j in range(n):
        for i in range(j):
            common = sum(1 for c in range(n) if nb(masks, c, i) and nb(masks, c, j))
            if (1 if nb(masks, i, j) else 2) < common:
                return True
    return False


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def cnt_term(masks):
    return f"cnt G {len(masks)} {lean_list(masks)}"


def cmd_lean(args):
    import math
    levels = sc.enumerate_levels(args.levels, K)
    const, terms, target = build_target(levels)
    used, eqcache, rest = eliminate(levels, target, args.prefer)
    if rest:
        raise RuntimeError("the combination leaves a remainder")
    used = {k: c for k, c in used.items() if c != 0}
    den = 1
    for c in list(used.values()) + list(target.values()):
        den = den * c.denominator // math.gcd(den, c.denominator)
    order = sorted(used, key=lambda z: (z[0][0], len(z[0][1]), z[0][1], z[1]))
    out = []
    out.append("module\n\npublic import Conway99.CountExtension\n\n@[expose] public section\nset_option autoImplicit false\n")
    out.append("namespace Conway99\n\nvariable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n")
    check = {}
    names = []
    for idx, (gk, sub) in enumerate(order):
        n = gk[0]
        L, tau = representative(gk)
        S = sorted(tau[a] for a in sub)
        need = sum(1 << a for a in S)
        cert = []
        for A in range(1 << n):
            if A & need != need:
                continue
            X = L + [A]
            if is_bad(X):
                continue
            ck, lab = canon_map(n + 1, mask_edges(X))
            R, tau2 = representative(ck)
            q = [tau2[lab[a]] for a in range(n + 1)]
            pp = [0] * (n + 1)
            for a in range(n + 1):
                pp[q[a]] = a
            for j in range(n + 1):
                for i in range(j):
                    if nb(X, pp[i], pp[j]) != ((R[j] >> i) & 1):
                        raise RuntimeError("relabelling is wrong")
            cert.append((A, R, pp, q, ck))
        adj = sc.adjacency(n, mask_edges(L))
        if len(S) == 0:
            t = V - n
            call = f"ext_zero hG {n} {lean_list(L)} {t}"
        elif len(S) == 1:
            t = K - len(adj[S[0]])
            call = f"ext_one hG {n} {lean_list(L)} {S[0]} {t}"
        else:
            a, b = S
            t = (1 if b in adj[a] else 2) - len(adj[a] & adj[b])
            call = f"ext_two hG {n} {lean_list(L)} {a} {b} {t}"
        ref_terms, ref_t = eqcache[(gk, sub)]
        if t != ref_t or sorted(c[4] for c in cert) != sorted(ck for _, ck, _ in ref_terms):
            raise RuntimeError("equation differs from the one used in the elimination")
        lhs = cnt_term(cert[-1][1])
        for c in reversed(cert[:-1]):
            lhs = f"{cnt_term(c[1])} + ({lhs})"
        entries = ",\n      ".join(f"({c[0]}, {lean_list(c[1])}, {lean_list(c[2])}, {lean_list(c[3])})" for c in cert)
        name = f"countEq{idx}"
        names.append((name, used[(gk, sub)] * den))
        out.append(f"theorem {name} (hG : IsConway99 G) :\n    {lhs} =\n      {t} * {cnt_term(L)} := by\n"
                   f"  have h := {call}\n      [{entries}]\n      (by decide +kernel)\n"
                   f"  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,\n"
                   f"    Nat.cast_one] using h\n")
        for c in cert:
            check[c[4]] = check.get(c[4], 0) + used[(gk, sub)]
        check[gk] = check.get(gk, 0) - used[(gk, sub)] * t
    for key in set(check) | set(target):
        if check.get(key, 0) != target.get(key, 0):
            raise RuntimeError("the combination does not give the target")
    pos = [(key, target[key] * den) for key in target if key[0] > 0]
    pos.sort(key=lambda z: (z[0][0], len(z[0][1]), z[0][1]))
    if any(c.denominator != 1 or c <= 0 for _, c in pos):
        raise RuntimeError("unexpected coefficient")
    constant = -target[(0, ())] * den
    if constant.denominator != 1:
        raise RuntimeError("unexpected constant")
    lhs = " +\n      ".join(f"{int(c)} * {cnt_term(representative(key)[0])}" for key, c in pos)
    combo = " +\n    ".join(f"({int(c)} : ℤ) * {name} hG" for name, c in names)
    out.append(f"theorem prism_count_identity (hG : IsConway99 G) :\n    {lhs} =\n      {int(constant)} := by\n"
               f"  linear_combination {combo} +\n    ({int(constant)} : ℤ) * cnt_zero G []\n")
    pc = [c for key, c in pos if key == sc.prism_key()][0]
    bound = int(constant) // int(pc)
    others = "\n".join(f"  have h{i} := cnt_nonneg G {key[0]} {lean_list(representative(key)[0])}"
                        for i, (key, c) in enumerate(pos) if key != sc.prism_key())
    out.append(f"theorem cnt_prism_le (hG : IsConway99 G) : {cnt_term(PRISM)} ≤ {bound} := by\n"
               f"  have h := prism_count_identity hG\n{others}\n  omega\n")
    out.append("end Conway99\n")
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Conway99", "PrismCounts.lean")
    with open(path, "w") as f:
        f.write("\n".join(out))
    print("equations", len(order), "terms", sum(1 for _ in check), "denominator", den, "bound", bound)


def pval(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def solvable(rows, nvar, p, e):
    q = p ** e
    active = list(range(nvar))
    while rows:
        best = None
        for ri, (coef, b) in enumerate(rows):
            for j in active:
                if coef[j]:
                    v = pval(coef[j], p)
                    if best is None or v < best[0]:
                        best = (v, ri, j)
                        if v == 0:
                            break
            if best is not None and best[0] == 0:
                break
        if best is None:
            return all(b % q == 0 for _, b in rows)
        v, ri, j = best
        coef, b = rows[ri]
        pv = p ** v
        if b % pv != 0:
            return False
        mod = q // pv
        uinv = pow((coef[j] // pv) % mod, -1, mod) if mod > 1 else 0
        new_rows = []
        for rk, (c2, b2) in enumerate(rows):
            if rk == ri:
                continue
            a = c2[j]
            if a == 0:
                new_rows.append((c2, b2))
                continue
            f = (a // pv) * uinv
            c3 = [(x - f * y) % q for x, y in zip(c2, coef)]
            c3[j] = 0
            b3 = (b2 - f * b) % q
            if any(c3[k2] for k2 in active) or b3:
                new_rows.append((c3, b3))
        rows = new_rows
        active.remove(j)
    return True


def cmd_integrality(args):
    import math
    levels = sc.enumerate_levels(args.levels, args.k)
    value, cores, constraints = sc.triangular(levels, args.v, args.k, 0, 1)
    d = len(cores)
    rows = []
    primes = {}
    broken = []
    for key, (const, vec) in value.items():
        dd = const.denominator
        for a in vec.values():
            dd = dd * a.denominator // math.gcd(dd, a.denominator)
        if dd == 1:
            continue
        rows.append((const, vec, dd))
        if not vec:
            broken.append((key, const))
        n = dd
        pp = 2
        while pp * pp <= n:
            if n % pp == 0:
                primes[pp] = max(primes.get(pp, 0), pval(n, pp))
                while n % pp == 0:
                    n //= pp
            pp += 1
        if n > 1:
            primes[n] = max(primes.get(n, 0), 1)
    print("parameters", (args.v, args.k), "vertices up to", args.levels, "graphs", len(value), "free counts", d,
          "counts with a denominator", len(rows), "prime powers", primes, "determined counts that are not integers", len(broken))
    for key, c in broken[:4]:
        print("   not an integer:", key[0], "vertices", len(key[1]), "edges", c)
    if broken:
        return
    for p, e in sorted(primes.items()):
        q = p ** e
        system = []
        for const, vec, dd in rows:
            if dd % p:
                continue
            coef = [0] * d
            for j, a in vec.items():
                x = a * q
                coef[j] = (x.numerator * pow(x.denominator, -1, q)) % q
            x = -const * q
            system.append((coef, (x.numerator * pow(x.denominator, -1, q)) % q))
        print("   congruences modulo", q, ":", len(system), "solvable", solvable(system, d, p, e))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("size")
    s.add_argument("--levels", type=int, default=9)
    s.add_argument("--prefer", default="first")
    s.set_defaults(fn=cmd_size)
    w = sub.add_parser("show")
    w.add_argument("--levels", type=int, default=9)
    w.add_argument("--prefer", default="first")
    w.set_defaults(fn=cmd_show)
    g = sub.add_parser("lean")
    g.add_argument("--levels", type=int, default=9)
    g.add_argument("--prefer", default="first")
    g.set_defaults(fn=cmd_lean)
    q = sub.add_parser("integrality")
    q.add_argument("--levels", type=int, default=9)
    q.add_argument("--v", type=int, default=V)
    q.add_argument("--k", type=int, default=K)
    q.set_defaults(fn=cmd_integrality)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
