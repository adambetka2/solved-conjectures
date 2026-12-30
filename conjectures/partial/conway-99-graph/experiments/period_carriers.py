import argparse

import numpy as np

from period_pencil import PRIME, period_blocks
from sister_graphs import Graph, grids


def prisms(g):
    lines = np.array(g.tri)
    m = np.zeros((len(lines), g.v), dtype=int)
    for i in range(3):
        m[np.arange(len(lines)), lines[:, i]] = 1
    return int(((m@g.A@m.T == 3) & (m@m.T == 0)).sum()//2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--prime", type=int, choices=(PRIME, 65539), default=PRIME)
    args = parser.parse_args()
    for n in args.graphs:
        g = Graph(n)
        p = sum(b.shape[1] for b in period_blocks(g, args.prime))
        k, t = prisms(g), len(grids(g.A, g.nb))
        assert 6*t <= k
        print(f"G{n}", args.prime, "periods", p, "grids", t, "prisms", k, "squares over nine", len(g.S)//9,
              "periods below grids", p < t, "six times periods below prisms", 6*p <= k, flush=True)
