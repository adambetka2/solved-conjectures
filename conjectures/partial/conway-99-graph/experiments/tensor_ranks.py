import sys
import numpy as np
from sister_graphs import Graph


def nullity(x):
    values = np.linalg.eigvalsh(x @ x.T)
    return int((values < 1e-10 * values[-1]).sum())


def main(n):
    g = Graph(n)
    a = g.A.astype(float)
    v, d = g.v, g.d
    low = round((-1 - np.sqrt(4 * d - 7)) / 2)
    high = -1 - low
    j = np.ones((v, v)) / v
    up = (a - low * np.eye(v) - (d - low) * j) / (high - low)
    down = np.eye(v) - j - up
    squares = np.array([(x, y, s, t) for x, y, s, t in g.S])
    edges = np.array([(i, i) for i in range(v)] + list(g.E))
    size = len(squares) + 60
    rng = np.random.default_rng(0)
    parts = []
    for p in (up, down):
        q = p @ rng.standard_normal((v, size))
        r = p @ rng.standard_normal((v, size))
        parts.append(lambda x, y, q=q, r=r: q[x] * r[y] + q[y] * r[x])
    square = sum(f(squares[:, 0], squares[:, 1]) - f(squares[:, 2], squares[:, 3]) for f in parts)
    edge = sum(f(edges[:, 0], edges[:, 1]) for f in parts)
    m, k = nullity(square), nullity(edge)
    print(f"G{n}: vertices {v}, squares {len(squares)}, relations among square tensors {m}, "
          f"edge and vertex tensors {len(edges)}, relations among them {k}", flush=True)


if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or ["0"]):
        main(n)
