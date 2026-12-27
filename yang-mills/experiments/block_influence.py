import argparse
import itertools

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.optimize import minimize

UNIT = np.eye(4, dtype=int)


class Lattice:
    def __init__(self, side):
        self.side = side
        self.sites = np.stack(np.meshgrid(*[np.arange(side)] * 4, indexing="ij"), -1).reshape(-1, 4)
        self.odd = (self.sites % 2).sum(1)
        self.home = np.repeat(self.sites, 4, axis=0)

    def link(self, x, m):
        return 4 * (np.mod(x, self.side) @ np.array([self.side**3, self.side**2, self.side, 1])) + m

    def square(self, terms, n):
        rows = np.concatenate([np.arange(n)] * len(terms))
        cols = np.concatenate([c for c, _ in terms])
        vals = np.concatenate([np.full(n, v, float) for _, v in terms])
        a = sp.csr_matrix((vals, (rows, cols)), shape=(n, 4 * self.side**4))
        return (a.T @ a).tocsr()

    def plaquettes(self):
        x, l = self.sites, self.link
        return sum(self.square([(l(x, m), 1), (l(x + UNIT[m], n), 1), (l(x + UNIT[n], m), -1), (l(x, n), -1)], len(x))
                   for m in range(4) for n in range(m + 1, 4))

    def pins(self, kind):
        x, l, total = self.sites[self.odd == 0], self.link, 0
        for m in range(4):
            others, terms = [n for n in range(4) if n != m], []
            offsets = [(0, 0, 0)] if kind == "straight" else list(itertools.product(range(2), repeat=3))
            for y in offsets:
                h = np.zeros(4, int)
                for n, c in zip(others, y):
                    if c:
                        terms += [(l(x + h, n), 1 / len(offsets)), (l(x + h + 2 * UNIT[m], n), -1 / len(offsets))]
                        h = h + UNIT[n]
                terms += [(l(x + h, m), 1 / len(offsets)), (l(x + h + UNIT[m], m), 1 / len(offsets))]
            total = total + self.square(terms, len(x))
        return total

    def gauge(self, k):
        x, l = self.sites[self.odd == k], self.link
        return self.square([t for m in range(4) for t in ((l(x, m), 1), (l(x - UNIT[m], m), -1))], len(x))


def between_blocks(lattice, k, size):
    block, count = lattice.home // size, lattice.side // size
    here = np.where(np.all(block == 1, 1))[0]
    own = la.cholesky(k[here][:, here].toarray(), lower=True)
    norms = []
    for d in itertools.product((-1, 0, 1), repeat=4):
        there = np.where(np.all(block == (1 + np.array(d)) % count, 1))[0]
        m = k[here][:, there]
        if any(d) and m.nnz:
            other = la.cholesky(k[there][:, there].toarray(), lower=True)
            half = la.solve_triangular(own, m.toarray(), lower=True)
            norms.append(np.linalg.norm(la.solve_triangular(other, half.T, lower=True), 2))
    return len(norms), max(norms), sum(norms)


def between_links(lattice, k):
    cell = np.where(np.all(lattice.home < 2, 1))[0]
    label = (lattice.home % 2) @ np.array([8, 4, 2, 1]) * 4 + np.arange(len(lattice.home)) % 4
    m = k[cell].tocoo()
    same = cell[m.row] == m.col
    a, b, v = label[cell][m.row], label[m.col], np.abs(m.data)
    own, table = np.zeros(64), np.zeros((64, 64))
    np.add.at(own, a[same], v[same])
    np.add.at(table, (a[~same], b[~same]), v[~same])
    root = np.sqrt(own)
    return np.linalg.eigvalsh(table / root[:, None] / root)[-1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--gauges", type=float, nargs="+", default=[0.5, 1.0, 2.0, 4.0])
    a = ap.parse_args()
    print("influence in the limit of large beta with a flat coarse field, relative to the stiffness; a decay rule needs a sum below 1")
    for kind in ("straight", "averaged"):
        for size, side in ((2, 6), (4, 12)):
            lattice = Lattice(side)
            action = lattice.plaquettes() + a.pin * lattice.pins(kind)
            fixing = sum(lattice.gauge(k) for k in range(1, 5))
            rows = [(between_blocks(lattice, (action + g * fixing).tocsr(), size), g) for g in a.gauges]
            (count, top, total), g = min(rows, key=lambda r: r[0][2])
            print(f"  {kind:8s} pin {a.pin:.0f} blocks of side {size}: {count} neighbours, largest {top:.3f}, sum {total:.3f}, best gauge weight {g}", flush=True)
        lattice = Lattice(6)
        parts = [lattice.gauge(k) for k in range(1, 5)] + [lattice.pins(kind)]
        action = lattice.plaquettes()
        cost = lambda p: between_links(lattice, (action + sum(np.exp(min(c, 25.0)) * m for c, m in zip(p, parts))).tocsr())
        fits = [minimize(cost, np.log([g, g, g, g, pin]), method="Nelder-Mead", options={"maxiter": 800, "xatol": 1e-6, "fatol": 1e-9})
                for pin in (0.3, 1.0, 12.0, 1e4) for g in (0.8, 1.0, 1.2)]
        best = min(fits, key=lambda r: r.fun)
        print(f"  {kind:8s} single links, best weights found: {best.fun:.6f} with gauge weights {np.round(np.exp(best.x[:4]), 3)} and pin {np.exp(min(best.x[4], 25.0)):.3g}", flush=True)


if __name__ == "__main__":
    main()
