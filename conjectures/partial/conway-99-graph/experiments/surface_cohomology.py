import argparse
from collections import Counter

import numba
import numpy as np

from sister_graphs import build
from square_surfaces import Complex, incidence


@numba.njit(parallel=True, cache=False)
def eliminate(words, columns):
    rows, width, rank = words.shape[0], words.shape[1], 0
    for column in range(columns):
        word, bit = column // 64, np.uint64(1) << np.uint64(column % 64)
        pivot = rank
        while pivot < rows and not words[pivot, word] & bit:
            pivot += 1
        if pivot == rows:
            continue
        for w in range(word, width):
            words[rank, w], words[pivot, w] = words[pivot, w], words[rank, w]
        for i in numba.prange(rank + 1, rows):
            if words[i, word] & bit:
                for w in range(word, width):
                    words[i, w] ^= words[rank, w]
        rank += 1
        if rank == rows:
            break
    return rank


def binary_rank(matrix):
    packed = np.packbits(matrix.astype(np.uint8), axis=1, bitorder="little")
    padding = np.zeros((packed.shape[0], -packed.shape[1] % 8), np.uint8)
    words = np.ascontiguousarray(np.concatenate([packed, padding], 1)).view(np.uint64).copy()
    return eliminate(words, matrix.shape[1])


def cochains(g):
    faces = g.boundary()
    cuts = np.zeros((g.v, len(g.edges)), np.uint8)
    for (x, y), e in g.edges.items():
        cuts[x, e] = cuts[y, e] = 1
    assert not np.any((faces.astype(np.float32) @ cuts.T.astype(np.float32)) % 2)
    return faces, cuts


def links(g, x, y):
    n, face = len(g.squares), {t: k for k, t in enumerate(g.triangles)}
    pieces = []
    for length, row in g.spheres(x, y):
        pieces.append((length, set(row)))
    common = np.flatnonzero(g.a[x] * g.a[y])
    first, second = set(g.near[x]), set(g.near[y])
    union = first | second
    for p in common:
        sides = [n + face[tuple(sorted((c, int(p), int(np.flatnonzero(g.a[c] * g.a[p])[0]))))]
                 for c in (x, y)]
        component, stack = {int(p)}, [int(p)]
        while stack:
            a = stack.pop()
            for b in g.near[a]:
                cross = (a in first and b in second) or (a in second and b in first)
                if b in union and cross and b not in component:
                    component.add(b)
                    stack.append(b)
        squares = {int(g.square[y, c]) for c in component if c in first - second}
        squares |= {int(g.square[x, c]) for c in component if c in second - first}
        for _, faces in pieces:
            if faces & set(range(n)) == squares:
                faces.symmetric_difference_update(sides)
    return pieces


def prisms(g):
    n, rows, at = len(g.squares), [], [[] for _ in range(g.v)]
    for k, triangle in enumerate(g.triangles):
        for x in triangle:
            at[x].append(k)
    for k, triangle in enumerate(g.triangles):
        near = Counter(j for x in triangle for y in g.near[x] for j in at[y]
                       if not set(g.triangles[j]) & set(triangle))
        for j, count in near.items():
            if count == 3 and k < j:
                mate = {x: next(y for y in g.triangles[j] if g.a[x, y]) for x in triangle}
                x, y, z = triangle
                rows.append([g.square[x, mate[y]], g.square[y, mate[z]], g.square[z, mate[x]],
                             n + k, n + j])
    return rows


def study(index):
    a, _ = build(index)
    g = Complex(a.astype(np.int64))
    v, e, s, t = g.v, len(g.edges), len(g.squares), len(g.triangles)
    faces, _ = cochains(g)
    coboundaries = binary_rank(faces)
    first = e - (v - 1) - coboundaries
    x, y = np.nonzero(np.triu(g.far))
    surfaces, spheres, cycles = [], set(), Counter()
    for i, j in zip(x, y):
        pieces = links(g, int(i), int(j))
        whole = set()
        for _, face in pieces:
            whole ^= face
        surfaces.append(sorted(whole))
        cycles[len(pieces)] += 1
        spheres |= {frozenset(face) for _, face in pieces}
    dense = incidence(surfaces, s + t)
    assert not np.any((dense.astype(np.float32) @ faces.astype(np.float32)) % 2)
    rank = binary_rank(dense)
    second = s + t - rank - coboundaries
    spheres = [sorted(face) for face in spheres]
    local = [s + t - binary_rank(incidence(rows, s + t)) - coboundaries
             for rows in (spheres, spheres + prisms(g))]
    p = binary_rank(a.astype(np.uint8))
    q = v - p
    constant = e - (v - 1) - (p * (p - 1) // 2 + q * (q - 1) // 2 - s)
    parity = (2 * s + t - (p * (p - 1) // 2 + q * (q - 1) // 2) - binary_rank(g.turning())) // 2
    print("graph", index, "H1", first, "H2", second, "constant", constant, "predicted",
          constant + second - first, "measured", parity, "distinct spheres", len(spheres),
          "H2 after spheres", local[0], "and prisms", local[1],
          "cycles at a nonedge", dict(sorted(cycles.items())), flush=True)
    assert constant + second - first == parity


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(9))
    arguments = parser.parse_args()
    for number in arguments.graphs:
        study(number)
