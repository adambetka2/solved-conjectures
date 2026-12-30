import itertools
import numpy as np


def rook():
    v = list(itertools.product(range(3), repeat=2))
    return np.array([[int(a != b and (a[0] == b[0] or a[1] == b[1])) for b in v] for a in v])


def twenty():
    a = np.zeros((20, 20), int)
    for i in range(10):
        for x, y in ((i, (i + 1) % 10), (i, 10 + i), (10 + i, 10 + (i + 2) % 10)):
            a[x, y] = a[y, x] = 1
    return ((a @ a == 1) & ~np.eye(20, dtype=bool)).astype(int)


def fortytwo():
    steps = [(3, 0, 2, 4, 6, 1, 5), (5, 4, 0, 6, 3, 1, 2), (2, 4, 3, 0, 6, 5, 1),
             (2, 5, 6, 4, 1, 0, 3), (5, 0, 6, 2, 4, 3, 1), (1, 6, 3, 5, 4, 0, 2),
             (1, 5, 2, 0, 3, 6, 4), (3, 6, 0, 2, 1, 5, 4)]
    group = [tuple(range(7))]
    for g in group:
        group += [q for q in dict.fromkeys(tuple(g[i] for i in s) for s in steps)
                  if q not in group]
    at = {g: i for i, g in enumerate(group)}
    a = np.zeros((len(group),) * 2, int)
    for g in group:
        for s in steps:
            a[at[g], at[tuple(g[i] for i in s)]] = 1
    return a


def product(a, b):
    return np.kron(a, np.eye(len(b), dtype=int)) + np.kron(np.eye(len(a), dtype=int), b)


def check(name, a):
    n = len(a)
    near = [set(map(int, np.flatnonzero(r))) for r in a]
    edges = [(i, j) for i in range(n) for j in range(i) if a[i, j]]
    at = {p: t for t, (i, j) in enumerate(edges) for p in ((i, j), (j, i))}
    common = {len(near[i] & near[j]) for i, j in edges}
    apart = {len(near[i] & near[j]) for i in range(n) for j in range(i) if not a[i, j]}

    def third(x, y):
        return next(iter(near[x] & near[y]))

    def other(x, y, z):
        s = (near[x] & near[y]) - {z}
        return next(iter(s)) if len(s) == 1 else None

    rows = []
    for i, j in itertools.combinations(range(n), 2):
        r = np.zeros(len(edges))
        if a[i, j]:
            z = third(i, j)
            r[[at[i, j], at[i, z], at[j, z]]] = 1
        else:
            for c in near[i] & near[j]:
                r[at[i, c]] += 1
                r[at[j, c]] += 1
        rows.append(r)
    _, s, vt = np.linalg.svd(np.array(rows))
    k = vt[(s > 1e-9).sum():].T
    load = np.zeros(len(edges))
    gap = 0.0
    h = np.zeros((len(edges),) * 2)
    for u, y in at:
        for x in near[u] - {y}:
            v = None if a[x, y] else other(x, y, u)
            if v is None or a[u, v]:
                continue
            h[at[u, y], at[x, v]] = 1
            r, q, out = third(u, y), third(x, v), None
            if a[r, q]:
                out = at[r, q]
            else:
                b, c = other(r, x, u), other(r, v, y)
                if b is not None and c is not None and a[b, c]:
                    out = at[b, c]
            if out is not None:
                load[out] += 0.5
                gap = max(gap, abs(np.abs(k[at[u, y]] + k[at[x, v]]) - np.abs(k[out])).max(initial=0))
    total = float(load @ (k * k).sum(1))
    sums = np.zeros((n, len(edges)))
    for (x, _), t in at.items():
        sums[x, t] = 1
    joined = [[at[i, j], at[i, third(i, j)], at[j, third(i, j)]] for i, j in edges]
    sums = np.vstack([sums, np.array([np.bincount(t, minlength=len(edges)) for t in joined])])
    _, s, vt = np.linalg.svd(sums)
    thin = vt[(s > 1e-9).sum():].T
    least = np.linalg.eigvalsh(thin.T @ h @ thin)[0]
    print(f"{name}: vertices {n}, valency {len(near[0])}, least thin value {least:.3f} "
          f"against {3 - len(near[0])}, common neighbours {common} and {apart}, kernel {k.shape[1]}, "
          f"loads {load.min():g} to {load.max():g}, weighted load {total:.6f}, "
          f"limit {2 * k.shape[1]}, largest error in a relation {gap:.1e}")


if __name__ == "__main__":
    check("rook graph", rook())
    check("distance two in the dodecahedron", twenty())
    check("Cayley graph on 42 vertices", fortytwo())
    triangle = np.ones((3, 3), int) - np.eye(3, dtype=int)
    check("twenty vertices times a triangle", product(twenty(), triangle))
    check("twenty vertices times the rook graph", product(twenty(), rook()))
    check("rook graph times a triangle", product(rook(), triangle))
