import argparse

import numpy as np

from sister_graphs import Graph, characters


class Tests:
    def __init__(self, n, seed):
        self.g = g = Graph(n)
        self.v, k = g.v, g.d
        self.r, self.s = (4, -5) if k == 22 else (1, -2)
        a, one, j = g.A.astype(float), np.eye(self.v), np.ones((self.v, self.v))
        self.high = ((a-self.s*one)-(k-self.s)/self.v*j)/(self.r-self.s)
        self.low = ((a-self.r*one)-(k-self.r)/self.v*j)/(self.s-self.r)
        self.squares = np.array(g.S)
        self.reps = np.array(g.reps)
        self.order = np.argsort(g.o, kind="stable")
        self.starts = np.r_[0, np.cumsum(np.bincount(g.o, minlength=len(self.reps)))[:-1]]
        self.rng = np.random.default_rng(seed)
        self.columns = []

    def pairing(self, e):
        x, y, u, w = self.squares.T
        rows = np.zeros((len(self.reps), len(self.squares)))
        for a, q in enumerate(self.reps):
            p = self.squares[q]
            for (i, j), s in ((p[:2], 1), (p[2:], -1)):
                for (k, l), t in (((x, y), 1), ((u, w), -1)):
                    rows[a] += .5*s*t*(e[i, k]*e[j, l]+e[i, l]*e[j, k])
        return rows

    def rank(self, rows):
        total = 0
        for ch in characters(self.g.H):
            m = np.add.reduceat((rows*(ch[self.g.h]*self.g.s))[:, self.order], self.starts, axis=1)
            total += int((np.linalg.eigvalsh((m+m.conj().T)/2) > 1e-8).sum())
        return total

    def enlarge(self):
        y = self.rng.normal(size=self.v)
        for h in self.g.H:
            z = np.empty(self.v)
            z[h] = y
            self.columns.append(self.low@z)
        u, size, _ = np.linalg.svd(np.array(self.columns).T, full_matrices=False)
        u = u[:, size > 1e-8]
        return u@u.T


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(9))
    parser.add_argument("--steps", type=int, default=3)
    parser.add_argument("--seed", type=int, default=5)
    args = parser.parse_args()
    for n in args.graphs:
        t = Tests(n, args.seed)
        base, count = t.pairing(t.high), len(t.squares)
        high = round(np.trace(t.high))
        for step in range(args.steps+1):
            p = t.enlarge() if step else np.zeros((t.v, t.v))
            f = round(np.trace(p))
            size = high*(high+1)//2+f*(f+1)//2
            rank = t.rank(base+(t.pairing(p) if f else 0))
            print(f"G{n}", "f", f, "tests", size, "remainder", size-rank, "bound", count-rank,
                  "share of squares", round((count-rank)/count, 4), flush=True)
