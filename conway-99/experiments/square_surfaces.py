from collections import Counter

import numpy as np

from sister_dimensions import adjacency, golay, group


def binary_rank(matrix):
    packed = np.packbits(matrix, axis=1)
    padding = np.zeros((packed.shape[0], (-packed.shape[1]) % 8), np.uint8)
    words = np.concatenate([packed, padding], 1).view(np.uint64).copy()
    rank = 0
    for column in range(matrix.shape[1]):
        word = column // 64
        bit = np.uint64(1) << np.uint64((column % 64) // 8 * 8 + 7 - column % 8)
        hits = np.flatnonzero(words[rank:, word] & bit) + rank
        if len(hits) == 0:
            continue
        pivot = hits[0]
        if pivot != rank:
            words[[rank, pivot]] = words[[pivot, rank]]
        rest = hits[1:]
        if len(rest):
            words[rest] ^= words[rank]
        rank += 1
        if rank == len(words):
            break
    return rank


def incidence(rows, width):
    matrix = np.zeros((len(rows), width), np.uint8)
    for k, row in enumerate(rows):
        for s in row:
            matrix[k, s] ^= 1
    return matrix


class Complex:
    def __init__(self, a):
        self.a = a
        self.v = len(a)
        self.near = [np.flatnonzero(row).tolist() for row in a]
        self.far = (a @ a) * (1 - a) * (1 - np.eye(self.v, dtype=int)) > 0
        self.square = -np.ones((self.v, self.v), int)
        self.squares = []
        for x in range(self.v):
            for y in np.flatnonzero(self.far[x]):
                if self.square[x, y] < 0:
                    p, q = np.flatnonzero(a[x] * a[y])
                    for i, j in ((x, y), (y, x), (p, q), (q, p)):
                        self.square[i, j] = len(self.squares)
                    self.squares.append((x, int(y), int(p), int(q)))
        self.edges = {}
        faces = set()
        for x in range(self.v):
            for y in self.near[x]:
                if x < y:
                    self.edges[x, y] = len(self.edges)
                    z = int(np.flatnonzero(a[x] * a[y])[0])
                    faces.add(tuple(sorted((x, y, z))))
        self.triangles = sorted(faces)

    def turning(self):
        rows = []
        for x, y, p, q in self.squares:
            row = []
            for i, j in ((x, y), (y, x), (p, q), (q, p)):
                row += [self.square[i, w] for w in self.near[j] if self.far[i, w]]
            rows.append(row)
        return incidence(rows, len(self.squares))

    def boundary(self):
        edge = lambda x, y: self.edges[min(x, y), max(x, y)]
        rows = [[edge(i, j) for i in (x, y) for j in (p, q)] for x, y, p, q in self.squares]
        rows += [[edge(x, y), edge(y, z), edge(x, z)] for x, y, z in self.triangles]
        return incidence(rows, len(self.edges))

    def spheres(self, u, w):
        first, second = set(self.near[u]), set(self.near[w])
        union, seen, pieces = first | second, set(), []
        for start in union:
            if start in seen:
                continue
            seen.add(start)
            stack, cycle = [start], []
            while stack:
                x = stack.pop()
                cycle.append(x)
                for y in self.near[x]:
                    crossing = (x in first and y in second) or (x in second and y in first)
                    if y in union and crossing and y not in seen:
                        seen.add(y)
                        stack.append(y)
            row = [self.square[w, x] for x in cycle if x in first - second]
            row += [self.square[u, x] for x in cycle if x in second - first]
            pieces.append((len(cycle), row))
        return pieces

    def prisms(self):
        at = [[] for _ in range(self.v)]
        for k, triangle in enumerate(self.triangles):
            for x in triangle:
                at[x].append(k)
        rows = []
        for k, triangle in enumerate(self.triangles):
            links = Counter(j for x in triangle for y in self.near[x] for j in at[y]
                            if not set(self.triangles[j]) & set(triangle))
            for j, count in links.items():
                if count == 3 and k < j:
                    other = {x: next(y for y in self.triangles[j] if self.a[x, y]) for x in triangle}
                    x, y, z = triangle
                    rows.append([self.square[x, other[y]], self.square[y, other[z]],
                                 self.square[z, other[x]]])
        return rows


def main(sample=8600, seed=3):
    points, index, _, add, _ = group(5)
    g = Complex(adjacency(243, add, [index[s] for s in golay()[1]]).astype(np.int64))
    squares, triangles = len(g.squares), len(g.triangles)
    print("squares", squares, "rank of turning", binary_rank(g.turning()))
    closed = squares + triangles - binary_rank(g.boundary())
    print("dimension of closed surfaces", closed)
    x, y = np.nonzero(np.triu(g.far))
    rows, lengths = [], Counter()
    for i in np.random.default_rng(seed).permutation(len(x))[:sample]:
        pieces = g.spheres(int(x[i]), int(y[i]))
        lengths[tuple(sorted(n for n, _ in pieces))] += 1
        rows += [row for _, row in pieces]
    print("cycle lengths", dict(lengths))
    print("span of", len(rows), "spheres", binary_rank(incidence(rows, squares)))
    prisms = g.prisms()
    print("span with", len(prisms), "prisms", binary_rank(incidence(rows + prisms, squares)))


if __name__ == "__main__":
    main()
