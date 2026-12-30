import argparse

import numpy as np

from sister_graphs import Graph, grids


def supported(g, chosen):
    inside = np.zeros(g.v, bool)
    inside[list(chosen)] = True
    s = np.array(g.S)
    squares = np.flatnonzero(inside[s[:, :2]].any(axis=1) & inside[s[:, 2:]].any(axis=1))
    place, rows, cols, vals = {}, [], [], []
    for c, q in enumerate(squares):
        x, y, u, v = g.S[q]
        for i, j, sign in ((x, y, 1), (y, x, 1), (u, v, -1), (v, u, -1)):
            for a, b in [(i, j)] + [(int(k), j) for k in g.nb[i]] + [(i, int(k)) for k in g.nb[j]]:
                if a <= b:
                    rows.append(place.setdefault((a, b), len(place)))
                    cols.append(c)
                    vals.append(sign)
    m = np.zeros((len(place), len(squares)))
    np.add.at(m, (rows, cols), vals)
    w = np.linalg.eigvalsh(m.T @ m)
    turns = sum(inside[list(t)].all() for t in g.tri)
    return len(squares), int((w < 1e-8 * w[-1]).sum()), turns


def rotation(g, t):
    a, b, c = g.tri[t]
    w = np.zeros((g.v, g.v))
    for i, j in ((a, b), (b, c), (c, a)):
        w[i, j], w[j, i] = 1, -1
    return g.A @ w - w @ g.A


def brackets(g, trials):
    rng = np.random.default_rng(0)
    at = [[t for t, face in enumerate(g.tri) if x in face] for x in range(g.v)]
    s, close = np.array(g.S), (g.A > 0) | np.eye(g.v, dtype=bool)
    out = []
    for _ in range(trials):
        x = rng.integers(g.v)
        y = rng.choice(g.nb[x])
        z = rng.choice(g.nb[y])
        a, b, c = (rotation(g, rng.choice(at[k])) for k in (x, y, z))
        d = a @ b - b @ a
        d = d @ c - c @ d
        size = (d ** 2).sum()
        if size:
            wrong = d[s[:, 0], s[:, 1]] + d[s[:, 2], s[:, 3]]
            out.append((((d ** 2)[close]).sum() + 2 * (wrong ** 2).sum()) / size)
    return len(out), round(min(out) ** 0.5, 3)


def study(index):
    g = Graph(index)
    a, b, c = g.tri[0]
    near = [set(map(int, g.nb[x])) for x in (a, b, c)]
    regions = {"triangle": {a, b, c}, "vertex neighborhood": near[0] | {a},
               "grid": set(grids(g.A, g.nb)[0]), "edge neighborhood": near[0] | near[1],
               "triangle neighborhood": near[0] | near[1] | near[2]}
    for name, chosen in regions.items():
        print(f"G{index} {name}: vertices {len(chosen)} (squares, solutions, rotations)", supported(g, chosen), flush=True)
    print(f"G{index} triple brackets: nonzero, least relative violation", brackets(g, 120), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graph", type=int, choices=range(1, 9))
    study(parser.parse_args().graph)
