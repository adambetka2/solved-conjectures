from collections import Counter
from itertools import combinations

import numpy as np

PRIME = 1000003


def rook():
    return np.array([[int(a != b and (a // 3 == b // 3 or a % 3 == b % 3)) for b in range(9)]
                     for a in range(9)])


def clebsch():
    return np.array([[int(a ^ b in (1, 2, 4, 8, 15)) for b in range(16)] for a in range(16)])


def gewirtz():
    residues = {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}
    rows = [sum(1 << ((r + i) % 23) for r in residues) for i in range(23)]
    rows = [w | ((bin(w).count("1") & 1) << 23) for w in rows]
    code = {0}
    for w in rows:
        if w not in code:
            code |= {c ^ w for c in code}
    octads = [c for c in code if bin(c).count("1") == 8]
    assert len(code) == 4096 and len(octads) == 759
    blocks = [c for c in octads if c & 1 and c & 2 and not c & 4]
    return np.array([[int(bin(b & c).count("1") == 2) for c in blocks] for b in blocks])


def rank_mod(matrix):
    m, rank = matrix % PRIME, 0
    for column in range(m.shape[1]):
        hits = np.flatnonzero(m[rank:, column])
        if len(hits) == 0:
            continue
        pivot = rank + hits[0]
        m[[rank, pivot]] = m[[pivot, rank]]
        m[rank] = m[rank] * pow(int(m[rank, column]), -1, PRIME) % PRIME
        rows = np.flatnonzero(m[:, column])
        rows = rows[rows != rank]
        m[rows] = (m[rows] - np.outer(m[rows, column], m[rank])) % PRIME
        rank += 1
        if rank == len(m):
            break
    return rank


def study(name, a):
    v, k = len(a), int(a[0].sum())
    square = a @ a
    far = (a == 0) & ~np.eye(v, dtype=bool)
    lam, mu = set(square[a == 1].tolist()), set(square[far].tolist())
    assert len(lam) == 1 and mu == {2} and set(a.sum(1).tolist()) == {k}
    lam = lam.pop()
    root = round(((lam - 2) ** 2 + 4 * (k - 2)) ** 0.5)
    r, s = (lam - 2 + root) // 2, (lam - 2 - root) // 2
    index, count = {}, 0
    for x, y in combinations(range(v), 2):
        if far[x, y] and (x, y) not in index:
            p, q = np.flatnonzero(a[x] * a[y])
            for i, j, e in ((x, y, 1), (y, x, 1), (p, q, -1), (q, p, -1)):
                index[i, j] = (count, e)
            count += 1
    basis = np.zeros((count, v, v), dtype=np.int64)
    for (i, j), (t, e) in index.items():
        basis[t, i, j] = e
    image = a @ basis + basis @ a - (r + s) * basis
    dimension = count - rank_mod(image.reshape(count, -1).T.copy())
    vectors = np.eye(v) - np.ones((v, v)) / v
    positive = vectors @ (a - s * np.eye(v)) / (r - s)
    negative = vectors @ (r * np.eye(v) - a) / (r - s)
    mixed = positive @ basis @ negative
    mixed = (mixed + mixed.transpose(0, 2, 1)).reshape(count, -1) / 2
    test = np.eye(count) - mixed @ mixed.T
    spectrum = np.linalg.eigvalsh(test)
    first, second = np.trace(test), np.sum(test * test)
    print(name, (v, k, lam, 2), "squares", count, "m", dimension, "ratio", round(dimension / count, 4),
          "two moments", round(count - first ** 2 / second, 2))
    print("  eigenvalues", sorted(Counter(np.round(spectrum, 4).tolist()).items()))


if __name__ == "__main__":
    study("rook", rook())
    study("Clebsch", clebsch())
    study("Gewirtz", gewirtz())
