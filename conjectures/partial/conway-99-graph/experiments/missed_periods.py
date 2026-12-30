import argparse

import numpy as np
from flint import nmod_mat

from outer_surfaces import region, restrictions
from period_pencil import Graph, PRIME, nullspace, period_blocks


def rank(a, q):
    return nmod_mat((a % q).tolist(), q).rank() if a.size else 0


def window(g, tips):
    keep = np.ones(g.v, dtype=bool)
    for i in tips:
        keep &= region(g, g.tri[i])
    return keep


def missed(g, periods, tips, q):
    c, squares, triangles = restrictions(g, window(g, tips))
    c = c[:, :-1]
    values = np.vstack([periods[squares], np.zeros((len(triangles), periods.shape[1]), dtype=np.int64)])
    basis = nullspace(np.hstack([c, values]), q)[c.shape[1]:]
    if basis.size:
        form, r = nmod_mat(basis.T.tolist(), q).rref()
        basis = np.array(form.tolist(), dtype=np.int64)[:r].T
    return len(c)-rank(c, q), basis


def common(a, b, q):
    if not a.size or not b.size:
        return np.empty((a.shape[0], 0), dtype=np.int64)
    return a@nullspace(np.hstack([a, b]), q)[:a.shape[1]] % q


def position(g, s, t):
    if set(s) & set(t):
        return "shared vertex"
    return f"{int(g.A[np.ix_(list(s), list(t))].sum())} edges"


def pairs(g, periods, q, first, samples, rng):
    _, base = missed(g, periods, [first], q)
    print("  missed at", g.tri[first], base.shape[1], flush=True)
    groups = {}
    for i in rng.permutation(len(g.tri)):
        if i != first:
            groups.setdefault(position(g, g.tri[first], g.tri[i]), []).append(i)
    for name in sorted(groups):
        rows = []
        for i in groups[name][:samples]:
            _, other = missed(g, periods, [i], q)
            rows.append((other.shape[1], common(base, other, q).shape[1]))
        print("  ", name, "triangles", len(groups[name]), "missed and common", rows, flush=True)


def windows(g, periods, q, size, samples, rng):
    left, room = np.eye(periods.shape[1], dtype=np.int64), 0
    for _ in range(samples):
        capacity, other = missed(g, periods, rng.choice(len(g.tri), size, replace=False), q)
        left, room = common(left, other, q), room+capacity
        print("  capacity", capacity, "missed", other.shape[1], "missed by all so far", left.shape[1],
              "periods minus total capacity", periods.shape[1]-room, flush=True)
        if not left.shape[1]:
            break


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--prime", type=int, choices=(PRIME, 65539), default=PRIME)
    parser.add_argument("--triangle", type=int, default=0)
    parser.add_argument("--avoid", type=int, default=0)
    parser.add_argument("--samples", type=int, default=2)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    for n in args.graphs:
        g = Graph(n)
        periods = np.hstack([p[:len(g.S)] for p in period_blocks(g, args.prime)])
        rng = np.random.default_rng(args.seed)
        print(f"G{n}", args.prime, "periods", periods.shape[1], flush=True)
        if args.avoid:
            windows(g, periods, args.prime, args.avoid, args.samples, rng)
        else:
            pairs(g, periods, args.prime, args.triangle, args.samples, rng)
