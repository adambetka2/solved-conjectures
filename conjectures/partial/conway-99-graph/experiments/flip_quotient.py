import argparse
import time

from ortools.sat.python import cp_model

TRI = range(7)
ORBITS = [(i, j, e) for i in TRI for j in TRI if i < j for e in (1, -1)]
N = len(ORBITS)


def lines(a):
    return (ORBITS[a][0], ORBITS[a][1])


def shared(a, b):
    return len(set(lines(a)) & set(lines(b)))


def incidence(k, a):
    i, j, e = ORBITS[a]
    if k == i:
        return 1
    if k == j:
        return e
    return 0


def gram(a, b):
    return sum(incidence(k, a) * incidence(k, b) for k in TRI)


def conj(m, x, y):
    z = m.NewBoolVar("")
    m.AddBoolAnd([x, y]).OnlyEnforceIf(z)
    m.AddBoolOr([x.Not(), y.Not(), z])
    return z


def build(mode):
    m = cp_model.CpModel()
    pos = {}
    neg = {}
    par = {}
    for a in range(N):
        for b in range(a + 1, N):
            pos[a, b] = m.NewBoolVar(f"p{a}_{b}")
            neg[a, b] = m.NewBoolVar(f"q{a}_{b}")
            m.Add(pos[a, b] + neg[a, b] <= 1)
            if mode != "signed":
                par[a, b] = m.NewBoolVar(f"f{a}_{b}")
                m.Add(pos[a, b] + neg[a, b] + par[a, b] <= 1)

    def key(a, b):
        return (min(a, b), max(a, b))

    def p(a, b):
        return pos[key(a, b)]

    def q(a, b):
        return neg[key(a, b)]

    def f(a, b):
        return par[key(a, b)]

    others = {a: [b for b in range(N) if b != a] for a in range(N)}
    for a in range(N):
        m.Add(sum(p(a, b) + q(a, b) for b in others[a]) == 10)
        if mode != "signed":
            m.Add(sum(f(a, b) for b in others[a]) == 1)
        for k in TRI:
            cls = [b for b in others[a] if k in lines(b)]
            if mode != "unsigned":
                m.Add(sum(incidence(k, b) * (p(a, b) - q(a, b)) for b in cls) == 0)
            if mode != "signed":
                weight = 2 if k in lines(a) else 4
                m.Add(sum(p(a, b) + q(a, b) + 2 * f(a, b) for b in cls) == weight)
    for a in range(N):
        for b in range(a + 1, N):
            signed = []
            plain = []
            for c in range(N):
                if c == a or c == b:
                    continue
                if mode != "unsigned":
                    pp = conj(m, p(a, c), p(c, b))
                    qq = conj(m, q(a, c), q(c, b))
                    pq = conj(m, p(a, c), q(c, b))
                    qp = conj(m, q(a, c), p(c, b))
                    signed.append(pp + qq - pq - qp)
                    if mode == "both":
                        plain.append(pp + qq + pq + qp)
                elif mode == "unsigned":
                    u1 = m.NewBoolVar("")
                    m.Add(u1 == p(a, c) + q(a, c))
                    u2 = m.NewBoolVar("")
                    m.Add(u2 == p(c, b) + q(c, b))
                    plain.append(conj(m, u1, u2))
                if mode != "signed":
                    u1 = m.NewBoolVar("")
                    m.Add(u1 == p(a, c) + q(a, c))
                    u2 = m.NewBoolVar("")
                    m.Add(u2 == p(c, b) + q(c, b))
                    plain.append(2 * conj(m, u1, f(c, b)))
                    plain.append(2 * conj(m, f(a, c), u2))
            if mode != "unsigned":
                m.Add(sum(signed) + p(a, b) - q(a, b) + gram(a, b) == 0)
            if mode != "signed":
                m.Add(sum(plain) + p(a, b) + q(a, b) + 2 * f(a, b) + shared(a, b) == 4)
    return m, p, q, (f if mode != "signed" else None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["unsigned", "signed", "both"])
    ap.add_argument("--seconds", type=float, default=600)
    ap.add_argument("--workers", type=int, default=6)
    args = ap.parse_args()
    m, p, q, f = build(args.mode)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    t0 = time.time()
    res = solver.Solve(m)
    print("mode", args.mode, "status", solver.StatusName(res), "time", round(time.time() - t0, 1),
          "conflicts", solver.NumConflicts(), "branches", solver.NumBranches(), flush=True)
    if res in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for a in range(N):
            row = ""
            for b in range(N):
                if b == a:
                    row += "."
                elif f is not None and solver.Value(f(a, b)):
                    row += "2"
                elif solver.Value(p(a, b)):
                    row += "+"
                elif solver.Value(q(a, b)):
                    row += "-"
                else:
                    row += "."
            print(ORBITS[a], row)


if __name__ == "__main__":
    main()
