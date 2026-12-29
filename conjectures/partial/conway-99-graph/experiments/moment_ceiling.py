import itertools

import numpy as np

from sister_dimensions import adjacency, golay, grid, group


def ceilings(scale=3, top=12):
    n, d, r = 4157 // scale, 2079 // scale, 2376 // scale
    Q, _ = np.linalg.qr(np.random.default_rng(0).standard_normal((n, d)))
    values = np.clip(np.linalg.eigvalsh(Q[:r].T @ Q[:r]), 0, 1)
    print("model atom", scale * int((values > 1 - 1e-9).sum()))
    for degree in range(1, top + 1):
        basis = np.polynomial.legendre.legvander(2 * values - 1, degree)
        ones = np.ones(degree + 1)
        print(2 * degree, "moments:", round(scale / (ones @ np.linalg.solve(basis.T @ basis, ones)), 1))


def second_moment(name, n, steps):
    points, index, _, add, _ = group(n)
    A = adjacency(len(points), add, [index[s] for s in steps])
    c = int(A[0].sum()) - 2
    common = lambda a, b: [int(t) for t in np.flatnonzero(A[a] & A[b])]
    rows = set()
    for y in range(1, len(A)):
        if A[0, y]:
            continue
        u, v = common(0, y)
        D = np.zeros_like(A)
        D[0, y] = D[y, 0] = 1
        D[u, v] = D[v, u] = -1
        M = A @ D @ A
        total = 0
        for a, b in itertools.combinations(range(len(A)), 2):
            if not A[a, b]:
                i, j = common(a, b)
                total += (M[a, b] - M[i, j]) ** 2
        third = lambda a, b: common(a, b)[0]
        prisms = A[third(0, u), third(y, v)] + A[third(0, v), third(y, u)]
        cubes = 0
        for a in map(int, np.flatnonzero(A[0])):
            if a in (u, v) or A[a, u] or A[a, v]:
                continue
            i = next(t for t in common(a, u) if t)
            j = next(t for t in common(a, v) if t)
            if not A[i, j]:
                cubes += int(A[next(t for t in common(i, j) if t != a), y])
        double = 0
        for p, q in ((0, y), (u, v)):
            for a in map(int, np.flatnonzero(A[p])):
                i = third(p, a)
                if a < i:
                    for b in map(int, np.flatnonzero(A[q])):
                        j = third(q, b)
                        double += int(len({a, b, i, j}) == 4 and A[i, b] and A[a, j])
        rows.add((float(total / 8), float(c * c / 2 + 3 * c + (prisms + cubes - double) / 2)))
    print(name, "(direct, formula):", sorted(rows))


if __name__ == "__main__":
    ceilings()
    second_moment("grid", *grid())
    second_moment("243 vertices", *golay())
