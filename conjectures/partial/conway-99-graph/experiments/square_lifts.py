import argparse
import time

import numpy as np
from scipy import sparse

from sister_graphs import Graph, characters


def exponents(group):
    permutations = np.array(group)
    index = {x: i for i, x in enumerate(permutations[:, 0])}
    assert len(index) == len(group)
    product = np.array([[index[x] for x in row[permutations[:, 0]]] for row in permutations])
    assert np.array_equal(permutations[product], permutations[:, permutations])
    values = np.array([np.rint(np.angle(z) * (3 / (2 * np.pi))).astype(int) % 3
                       for z in characters(group)])
    assert len(set(map(tuple, values))) == len(group)
    for c in values:
        assert np.array_equal(c[product], (c[:, None] + c[None, :]) % 3)
        if not c.any() or c[np.flatnonzero(c)[0]] == 1:
            yield c


def relations(g):
    assert len(g.reps) * len(g.H) == len(g.S)
    rows, cols, coeff = [], [], []
    for r, k in enumerate(g.reps):
        x, y, u, v = g.S[k]
        for j, (a, b) in enumerate(((x, y), (u, v))):
            terms = [(a, b)] + [(i, b) for i in g.nb[a]] + [(a, i) for i in g.nb[b]]
            for i, t in terms:
                z = g.value(i, t)
                if z:
                    rows.append(2*r+j)
                    cols.append(z[0])
                    coeff.append(z[1])
    q = np.array(cols)
    return np.array(rows), g.o[q], g.h[q], np.array(coeff) * g.s[q]


def block(n, terms, c):
    rows, cols, shifts, coeff = terms
    if not c.any():
        return sparse.csc_matrix((coeff, (rows, cols)), shape=(2*n, n))
    powers = np.array([[[1, 0], [0, 1]], [[0, -1], [1, -1]], [[-1, 1], [-1, 0]]])
    a = powers[c[shifts]]
    t, i, j = np.nonzero(a)
    return sparse.csc_matrix((coeff[t]*a[t, i, j], (2*rows[t]+i, 2*cols[t]+j)),
                             shape=(4*n, 2*n))


def lift_profile(matrix, depth):
    if depth < 2:
        raise ValueError("depth must be at least two")
    matrix = matrix.tocsc(copy=True)
    matrix.sum_duplicates()
    parity = {}
    seeds = []
    for j in range(matrix.shape[1]):
        a, b = matrix.indptr[j:j+2]
        ix, d = matrix.indices[a:b].tolist(), matrix.data[a:b].tolist()
        lo = sum(1 << i for i, v in zip(ix, d) if v & 1)
        hi = sum(1 << i for i, v in zip(ix, d) if v & 2)
        extra = [sum(1 << i for i, v in zip(ix, d) if v & (1 << k)) for k in range(2, depth)]
        while lo:
            p = lo.bit_length()
            if p not in parity:
                parity[p] = lo, hi, extra
                break
            u, v, tail = parity[p]
            if extra:
                carry = (hi & v) | ((hi ^ v) & (lo & u))
                for k, w in enumerate(tail):
                    s = extra[k]
                    extra[k] = s ^ w ^ carry
                    carry = (s & w) | ((s ^ w) & carry)
            hi ^= v ^ (lo & u)
            lo ^= u
        else:
            seeds.append([hi] + extra)
    profile = [len(seeds)]
    basis = {i: [a, b] + tail for i, (a, b, tail) in parity.items()}
    for level in range(1, depth):
        remainder = []
        for bits in seeds:
            while bits[0]:
                p = bits[0].bit_length()
                if p not in basis:
                    basis[p] = bits
                    break
                carry = 0
                for k in range(len(bits)):
                    s, w = bits[k], basis[p][k]
                    bits[k] = s ^ w ^ carry
                    carry = (s & w) | ((s ^ w) & carry)
            else:
                remainder.append(bits[1:])
        seeds = remainder
        profile.append(len(seeds))
    return np.array(profile)


def compare(index, depth):
    g = Graph(index)
    terms = relations(g)
    total = np.zeros(depth, dtype=int)
    for c in exponents(g.H):
        total += lift_profile(block(len(g.reps), terms, c), depth)
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(9))
    parser.add_argument("--depth", type=int, default=2)
    args = parser.parse_args()
    if args.depth < 2:
        parser.error("depth must be at least two")
    for number in args.graphs:
        start = time.monotonic()
        result = compare(number, args.depth)
        print(f"G{number}", *result, f"{time.monotonic()-start:.2f}s", flush=True)
