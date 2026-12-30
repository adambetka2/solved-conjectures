import argparse
import itertools

import numpy as np

from sister_graphs import build
from square_surfaces import Complex, binary_rank, incidence


def dodecahedron():
    r = (1 + 5 ** 0.5) / 2
    p = [t for t in itertools.product((-1, 1), repeat=3)]
    for a, b in itertools.product((-1, 1), repeat=2):
        p += [(0, a / r, b * r), (a / r, b * r, 0), (a * r, 0, b / r)]
    p = np.array(p, float)
    q = ((p[:, None] - p[None]) ** 2).sum(-1)
    near = np.isclose(q, (2 / r) ** 2).astype(int)
    assert (near.sum(0) == 3).all()
    two = near @ near
    np.fill_diagonal(two, 0)
    return (two > 0).astype(np.int64)


def product(a, b):
    return np.kron(a, np.eye(len(b), dtype=np.int64)) + np.kron(np.eye(len(a), dtype=np.int64), b)


def triangle():
    return np.ones((3, 3), np.int64) - np.eye(3, dtype=np.int64)


def graph(name):
    if name.isdigit():
        return build(int(name))[0].astype(np.int64)
    d = dodecahedron()
    return {"D": d, "DT": product(d, triangle()), "TTT": product(product(triangle(), triangle()), triangle())}[name]


def measure(a):
    g = Complex(a)
    b = g.boundary()
    f = incidence([*g.squares, *g.triangles], g.v)
    r = binary_rank(b)
    s = binary_rank(np.hstack([b, f]))
    c = b.astype(np.float64)
    e = np.linalg.eigvalsh(c.T @ c)
    k = int((e < 1e-7 * e[-1]).sum())
    parts = g.v - np.linalg.matrix_rank(np.diag(a.sum(0)) - a)
    first = len(g.edges) - (g.v - parts) - r
    lifted = g.v - (s - r)
    return k, first, lifted, parts, e[k]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", nargs="+")
    for name in parser.parse_args().graphs:
        k, first, lifted, parts, gap = measure(graph(name))
        print(name, "k", k, "h1", first, "lifted", lifted, "bound", lifted - parts + first, "gap", round(gap, 3), flush=True)
        assert k <= lifted - parts + first
