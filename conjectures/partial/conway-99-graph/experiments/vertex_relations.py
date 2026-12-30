import numpy as np

from sister_dimensions import adjacency, golay, group


class Equations:
    def __init__(self, a):
        self.a, self.v = a, len(a)
        self.near = [np.flatnonzero(row) for row in a]
        self.far = (a @ a) * (1 - a) * (1 - np.eye(self.v, dtype=int)) > 0
        self.square = -np.ones((self.v, self.v), int)
        self.sign = np.zeros((self.v, self.v))
        self.count = 0
        for x in range(self.v):
            for y in np.flatnonzero(self.far[x]):
                if self.square[x, y] < 0:
                    p, q = np.flatnonzero(a[x] * a[y])
                    for i, j, e in ((x, y, 1), (y, x, 1), (p, q, -1), (q, p, -1)):
                        self.square[i, j], self.sign[i, j] = self.count, e
                    self.count += 1

    def at(self, vertices):
        chosen = set(int(x) for x in vertices)
        pairs = [(x, y) for x in range(self.v) for y in range(x + 1, self.v)
                 if self.far[x, y] and (x in chosen or y in chosen)]
        matrix = np.zeros((len(pairs), self.count))
        for row, (x, y) in zip(matrix, pairs):
            for i, j in [(x, y)] + [(x, w) for w in self.near[y]] + [(w, y) for w in self.near[x]]:
                if self.far[i, j]:
                    row[self.square[i, j]] += self.sign[i, j]
        return matrix

    def report(self, name, vertices):
        chosen = sorted(set(int(x) for x in vertices))
        matrix = self.at(chosen)
        spectrum = np.linalg.eigvalsh(matrix @ matrix.T)
        relations = int((spectrum < 1e-6).sum())
        commutators = (len(chosen) - 1) * (len(chosen) - 2) // 2
        print(name, "vertices", len(chosen), "equations", len(matrix), "relations", relations,
              "commutators", commutators, "smallest nonzero", round(float(spectrum[relations]), 3),
              flush=True)


def main(seed=1):
    points, index, _, add, _ = group(5)
    a = adjacency(243, add, [index[s] for s in golay()[1]]).astype(np.int64)
    e, rng = Equations(a), np.random.default_rng(seed)
    for size in (8, 15, 22, 30, 40):
        e.report("random", rng.choice(e.v, size, replace=False))
    x, y = 0, int(e.near[0][0])
    z = int(np.flatnonzero(e.far[0])[0])
    e.report("closed neighborhood", [x, *e.near[x]])
    pair = sorted({x, y, *map(int, e.near[x]), *map(int, e.near[y])})
    e.report("closed neighborhoods of an edge", pair)
    removed = next(int(t) for t in e.near[y] if t != x and not a[t, x])
    added = next(t for t in range(e.v) if t not in pair and not a[t, x] and not a[t, y])
    e.report("the same with one vertex exchanged", [t for t in pair if t != removed] + [added])
    e.report("closed neighborhoods of a nonedge", [x, z, *e.near[x], *e.near[z]])


if __name__ == "__main__":
    main()
