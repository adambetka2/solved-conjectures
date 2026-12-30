import argparse
from collections import Counter

import numpy as np

from sister_graphs import Graph, columns, grids, rk


def separated(g, size, rng):
    chosen, free = [], np.ones(g.v, bool)
    while len(chosen) < size and free.any():
        x = int(rng.choice(np.flatnonzero(free)))
        chosen.append(x)
        free[x] = False
        free[g.nb[x]] = False
    return chosen


def remote(g, chosen):
    near = np.zeros(g.v, bool)
    near[chosen] = True
    near[g.A[chosen].any(axis=0)] = True
    return int((~near[np.array(g.tri)]).all(axis=1).sum())


def extending(g, basis, chosen):
    f = columns(g, chosen)
    return rk(g.apply(f[np.flatnonzero(np.diff(f.indptr))], basis))


def study(index, sizes, trials):
    g = Graph(index)
    basis = list(g.blocks(-1))
    m = sum(u.shape[1] * (1 if real else 2) for real, _, u in basis)
    print(f"G{index} squares {len(g.S)} dimension {m}", flush=True)
    rng = np.random.default_rng(0)
    for size in sizes:
        found = Counter()
        for _ in range(trials):
            w = separated(g, size, rng)
            if len(w) < size:
                continue
            law, read, far = size * (g.v - g.d - 1 - size), extending(g, basis, w), remote(g, w)
            found[law, law - read, m - read, far, max(0, law + far - m)] += 1
        print(f"  G{index} {size} columns (law, blocked, hidden, far triangles, forced) {dict(found)}", flush=True)


def lines(index, trials):
    g = Graph(index)
    basis = list(g.blocks(-1))
    rng = np.random.default_rng(1)
    cells = grids(g.A, g.nb)
    inside = np.zeros((len(cells), g.v), int)
    for i, cell in enumerate(cells):
        inside[i, list(cell)] = 1
    triples = Counter()
    for _ in range(trials // 4):
        w = separated_in(g, cells[rng.integers(len(cells))], rng)
        triples[3 * (g.v - g.d - 4) - extending(g, basis, w)] += 1
    held = Counter()
    for _ in range(trials):
        w = separated(g, 4, rng)
        blocked = 4 * (g.v - g.d - 5) - extending(g, basis, w)
        held[int(inside[:, w].sum(axis=1).max()), blocked] += 1
    print(f"G{index} blocked by three separated vertices of a grid {dict(triples)}; "
          f"random sets of four, (most vertices in one grid, blocked) {dict(sorted(held.items()))}", flush=True)


def separated_in(g, cell, rng):
    chosen, free = [], [int(x) for x in cell]
    while free:
        x = int(rng.choice(free))
        chosen.append(x)
        free = [y for y in free if y != x and not g.A[x, y]]
    return chosen


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+")
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 5, 6, 7, 9, 14])
    parser.add_argument("--trials", type=int, default=1)
    parser.add_argument("--grids", action="store_true")
    options = parser.parse_args()
    for graph in options.graphs:
        if options.grids:
            lines(graph, options.trials)
        else:
            study(graph, options.sizes, options.trials)
