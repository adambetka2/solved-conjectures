import sys
import time

from ortools.sat.python import cp_model

N = 16
T = [1] * 6 + [0] * 10


def load(path):
    blocks = open(path).read().split("solution\n")[1:]
    return [[list(map(int, line.split())) for line in b.strip().split("\n")[:N]] for b in blocks]


def refine(R, limit):
    m = cp_model.CpModel()
    D = {}
    for a in range(N):
        for b in range(a, N):
            if a == b:
                v = m.NewConstant(R[a][a] - 2 * T[a])
            else:
                r = R[a][b]
                v = m.NewIntVarFromDomain(cp_model.Domain.FromValues(list(range(-r, r + 1, 2))), f"d{a}_{b}")
            D[a, b] = v
            D[b, a] = v
    for a in range(N):
        for b in range(a, N):
            terms = []
            for c in range(N):
                p = m.NewIntVar(-16, 16, f"p{a}_{b}_{c}")
                m.AddMultiplicationEquality(p, [D[a, c], D[b, c]])
                terms.append(p)
            m.Add(sum(terms) + D[a, b] == (12 if a == b else 0))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = limit
    s.parameters.num_workers = 2
    return s.StatusName(s.Solve(m))


def main():
    mats = load(sys.argv[1])
    limit = float(sys.argv[2]) if len(sys.argv) > 2 else 120.0
    counts = {}
    start = time.time()
    for R in mats:
        status = refine(R, limit)
        counts[status] = counts.get(status, 0) + 1
    print(f"matrices {len(mats)} {counts} seconds {time.time() - start:.1f}")


if __name__ == "__main__":
    main()
