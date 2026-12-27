import argparse
import math
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def theta_binary(M):
    c = [0] * (M + 1)
    r = int(math.isqrt(4 * M)) + 2
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            v = x * x + x * y + 2 * y * y
            if v <= M:
                c[v] += 1
    return c


def coordinate_counts(limit):
    r = int(math.isqrt(limit))
    table = {(0, 0): 1}
    for _ in range(7):
        new = {}
        for (s, n2), cnt in table.items():
            for y in range(-r, r + 1):
                m2 = n2 + y * y
                if m2 > limit:
                    continue
                key = (s + y, m2)
                new[key] = new.get(key, 0) + cnt
        table = new
    return table


def theta_a6_pair(M):
    limit = (2 * M + 36) // 7 + 1
    table = coordinate_counts(max(limit, 2 * M))
    root = [0] * (M + 1)
    dual = [0] * (M + 1)
    for (s, n2), cnt in table.items():
        if s == 0 and n2 % 2 == 0 and n2 // 2 <= M:
            root[n2 // 2] += cnt
        if 0 <= s <= 6:
            val = 7 * n2 - s * s
            if val % 2 == 0 and val // 2 <= M:
                dual[val // 2] += cnt
    return root, dual


def mul(a, b, M):
    out = [0] * (M + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(0, M + 1 - i):
            y = b[j]
            if y:
                out[i + j] += x * y
    return out


def power(a, e, M):
    out = [1] + [0] * M
    for _ in range(e):
        out = mul(out, a, M)
    return out


def echelon(rows, width):
    rows = [list(r) for r in rows]
    basis = []
    piv = []
    for col in range(width):
        best = None
        for r in rows:
            if r[col] != 0:
                best = r
                break
        if best is None:
            continue
        rows.remove(best)
        inv = Fraction(1) / best[col]
        best = [x * inv for x in best]
        for k in range(len(rows)):
            if rows[k][col] != 0:
                f = rows[k][col]
                rows[k] = [x - f * y for x, y in zip(rows[k], best)]
        for k in range(len(basis)):
            if basis[k][col] != 0:
                f = basis[k][col]
                basis[k] = [x - f * y for x, y in zip(basis[k], best)]
        basis.append(best)
        piv.append(col)
    return basis, piv


def build(M, weight):
    tA = theta_binary(M)
    t6, t6d = theta_a6_pair(M)
    pA = [power(tA, e, M) for e in range(weight + 1)]
    p6 = [power(t6, e, M) for e in range(weight // 3 + 1)]
    p6d = [power(t6d, e, M) for e in range(weight // 3 + 1)]
    rows = []
    for b in range(weight // 3 + 1):
        for c in range(weight // 3 + 1 - b):
            a = weight - 3 * (b + c)
            F = mul(mul(pA[a], p6[b], M), p6d[c], M)
            G = mul(mul(pA[a], p6d[b], M), p6[c], M)
            w = Fraction(7) ** (b - c + 1 - weight // 2)
            rows.append([Fraction(x) for x in F] + [w * x for x in G])
    return tA, t6, t6d, rows


def exact_phase_one(A, b):
    m = len(A)
    n = len(A[0])
    rows = []
    for r in range(m):
        sign = 1 if b[r] >= 0 else -1
        rows.append([sign * x for x in A[r]] + [Fraction(1 if k == r else 0) for k in range(m)] + [sign * b[r]])
    basis = [n + r for r in range(m)]
    cost = [Fraction(0)] * n + [Fraction(1)] * m
    total = n + m
    while True:
        y_red = []
        for col in range(total):
            red = cost[col] - sum(cost[basis[r]] * rows[r][col] for r in range(m))
            y_red.append(red)
        enter = None
        for col in range(total):
            if y_red[col] < 0:
                enter = col
                break
        if enter is None:
            break
        leave = None
        best = None
        for r in range(m):
            if rows[r][enter] > 0:
                ratio = rows[r][total] / rows[r][enter]
                if best is None or ratio < best or (ratio == best and basis[r] < basis[leave]):
                    best = ratio
                    leave = r
        if leave is None:
            raise RuntimeError("unbounded phase one")
        pv = rows[leave][enter]
        rows[leave] = [x / pv for x in rows[leave]]
        for r in range(m):
            if r != leave and rows[r][enter] != 0:
                f = rows[r][enter]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[leave])]
        basis[leave] = enter
    value = sum(cost[basis[r]] * rows[r][total] for r in range(m))
    x = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            x[basis[r]] = rows[r][total]
    return value, x


def cmd_run(args):
    M = args.terms
    weight = args.weight
    tA, t6, t6d, rows = build(M, weight)
    print("binary form", tA[:8])
    print("A6", t6[:6], "its rescaled dual", t6d[:8])
    basis, piv = echelon(rows, M + 1)
    dim = len(basis)
    print("dimension of the space spanned", dim, "pivots", piv)
    if piv != list(range(dim)):
        print("the first coefficients are not free coordinates")
        return
    E = [r[: M + 1] for r in basis]
    H = [r[M + 1:] for r in basis]
    for roots in args.roots:
        var = list(range(2, dim))
        nv = len(var)
        shift = {2: Fraction(args.triangles)}
        def lin(series, m):
            const = series[0][m] + roots * series[1][m]
            coef = [series[i][m] for i in var]
            for k, i in enumerate(var):
                if i in shift:
                    const += shift[i] * coef[k]
            return const, coef
        eqs = []
        c0, cf = lin(H, 0)
        eqs.append((cf, [], Fraction(7) ** (1 - Fraction(args.detexp, 2).numerator // Fraction(args.detexp, 2).denominator) - c0))
        for m in range(1, args.dualmin):
            c0, cf = lin(H, m)
            eqs.append((cf, [], -c0))
        if args.dualroots:
            c0, cf = lin(H, args.dualmin)
            eqs.append((cf, [], roots - c0))
        ineq = []
        for m in range(args.dualmin, M + 1):
            c0, cf = lin(H, m)
            ineq.append((cf, -c0, ("partner", m)))
        for m in range(dim, M + 1):
            c0, cf = lin(E, m)
            ineq.append((cf, -c0, ("lattice", m)))
        for m, cap in args.cap:
            c0, cf = lin(E, m) if m < dim else lin(E, m)
            if m < 2:
                continue
            unit = [Fraction(1 if i == m else 0) for i in var] if m < dim else cf
            base = shift.get(m, Fraction(0)) if m < dim else c0
            ineq.append(([-x for x in unit], base - cap, ("cap", m)))
        for m, cap in args.dualcap:
            c0, cf = lin(H, m)
            ineq.append(([-x for x in cf], c0 - cap, ("dual cap", m)))
        ns = len(ineq)
        A = []
        b = []
        for cf, _, rhs in eqs:
            A.append(list(cf) + [Fraction(0)] * ns)
            b.append(Fraction(rhs))
        for k, (cf, rhs, tag) in enumerate(ineq):
            A.append(list(cf) + [Fraction(-1) if t == k else Fraction(0) for t in range(ns)])
            b.append(Fraction(rhs))
        for r in range(len(A)):
            nrm = max(abs(x) for x in A[r] + [b[r]])
            if nrm != 0:
                A[r] = [x / nrm for x in A[r]]
                b[r] = b[r] / nrm
        value, x = exact_phase_one(A, b)
        if value == 0:
            sol = [Fraction(1), Fraction(roots)] + [x[k] + shift.get(i, 0) for k, i in enumerate(var)]
            f = [sum(E[i][m] * sol[i] for i in range(dim)) for m in range(M + 1)]
            g = [sum(H[i][m] * sol[i] for i in range(dim)) for m in range(M + 1)]
            ok = all(v >= 0 for v in f) and all(v >= 0 for v in g) and all(g[m] == 0 for m in range(1, args.dualmin))
            print("roots", roots, "FEASIBLE; checked exactly:", ok)
            print("   lattice series", [str(v) for v in f[:6]])
            print("   partner series", [str(v) for v in g[:13]])
            print("   vanishing coefficients: lattice", [m for m in range(M + 1) if f[m] == 0][:12],
                  "partner", [m for m in range(M + 1) if g[m] == 0][:16])
        else:
            print("roots", roots, "INFEASIBLE in exact arithmetic with", M, "terms; phase-one value", float(value))


def solve_exact(Mx, rhs):
    n = len(Mx)
    aug = [list(Mx[r]) + [rhs[r]] for r in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    return [aug[r][n] for r in range(n)]


def cmd_relations(args):
    M = args.terms
    weight = args.weight
    tA, t6, t6d, rows = build(M, weight)
    basis, piv = echelon(rows, M + 1)
    dim = len(basis)
    E = [r[: M + 1] for r in basis]
    H = [r[M + 1:] for r in basis]
    top = dim - 3
    names = ["1 (from the lattice)", "roots"] + [f"b{m}" for m in range(0, top + 1)]
    matrix = []
    for i in range(dim):
        matrix.append([Fraction(1 if i == 0 else 0), Fraction(1 if i == 1 else 0)] + [H[i][m] for m in range(0, top + 1)])
    def express(series, m):
        rhs = [series[i][m] for i in range(dim)]
        sol = solve_exact([list(col) for col in zip(*[[matrix[i][j] for i in range(dim)] for j in range(dim)])], rhs)
        return sol
    for label, series, ms in (("a", E, args.lattice), ("b", H, args.partner)):
        for m in ms:
            sol = express(series, m)
            if sol is None:
                print("the chosen coefficients are not independent")
                return
            const = sol[0] + sol[2]
            terms = [f"{sol[1]}*roots"] + [f"{sol[2 + k]}*b{k}" for k in range(args.dualmin, top + 1) if sol[2 + k] != 0]
            low = [sol[2 + k] for k in range(1, args.dualmin)]
            print(f"{label}{m} = {const} + " + " + ".join(terms))


def cmd_control(args):
    M = args.terms
    weight = 22
    tA, t6, t6d, rows = build(M, weight)
    basis, piv = echelon(rows, M + 1)
    dim = len(basis)
    E = [r[: M + 1] for r in basis]
    H = [r[M + 1:] for r in basis]
    e4 = [1] + [240 * sum(d ** 3 for d in range(1, n + 1) if n % d == 0) for n in range(1, M + 1)]
    e4_7 = [0] * (M + 1)
    for n in range(0, M // 7 + 1):
        e4_7[7 * n] = e4[n]
    f = mul(power(tA, 2, M), power(e4, 5, M), M)
    g = mul(power(tA, 2, M), power(e4_7, 5, M), M)
    pf = [sum(E[i][m] * f[i] for i in range(dim)) for m in range(M + 1)]
    pg = [sum(H[i][m] * f[i] for i in range(dim)) for m in range(M + 1)]
    print("control lattice: binary form twice plus five copies of E8; rank 44, determinant 49")
    print("   its series", f[:5], "series of the rescaled dual", g[:9])
    print("   series reproduced from its first", dim, "coefficients:", all(pf[m] == f[m] for m in range(M + 1)))
    print("   series of the rescaled dual predicted correctly:", all(pg[m] == g[m] for m in range(M + 1)))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--terms", type=int, default=40)
    r.add_argument("--weight", type=int, default=22)
    r.add_argument("--dualmin", type=int, default=7)
    r.add_argument("--triangles", type=int, default=462)
    r.add_argument("--roots", type=int, nargs="+", default=[0, 2, 4, 6])
    r.add_argument("--detexp", type=int, default=2)
    r.add_argument("--dualroots", action="store_true")
    r.add_argument("--cap", type=int, nargs=2, action="append", default=[])
    r.add_argument("--dualcap", type=int, nargs=2, action="append", default=[])
    r.set_defaults(fn=cmd_run)
    c = sub.add_parser("control")
    c.add_argument("--terms", type=int, default=40)
    c.set_defaults(fn=cmd_control)
    q = sub.add_parser("relations")
    q.add_argument("--terms", type=int, default=40)
    q.add_argument("--weight", type=int, default=22)
    q.add_argument("--dualmin", type=int, default=7)
    q.add_argument("--lattice", type=int, nargs="+", default=[2, 3])
    q.add_argument("--partner", type=int, nargs="+", default=[13, 14])
    q.set_defaults(fn=cmd_relations)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
