import argparse
import itertools

import numpy as np

import sister_graphs


def clebsch():
    return np.array([[int((i ^ j).bit_count() in (1, 4)) for j in range(16)] for i in range(16)])


def gewirtz():
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    points = [p for p in itertools.product(range(4), repeat=3) if next((c for c in p if c), 0) == 1]
    dot = lambda a, b: mul[a[0]][b[0]] ^ mul[a[1]][b[1]] ^ mul[a[2]][b[2]]
    lines = [frozenset(i for i, p in enumerate(points) if dot(p, l) == 0) for l in points]
    join = {(a, b): l for l in lines for a in l for b in l if a != b}
    ovals = []

    def extend(chosen, free):
        if len(chosen) == 6:
            ovals.append(frozenset(chosen))
            return
        for c in free:
            used = set().union(*(join[t, c] for t in chosen)) if chosen else {c}
            extend(chosen + [c], [d for d in free if d > c and d not in used])

    extend([], list(range(21)))
    block = [o for o in ovals if len(o & ovals[0]) % 2 == 0]
    return np.array([[int(not a & b) for b in block] for a in block])


def contact(A):
    squares, index, near = sister_graphs.squares(A)
    T = np.zeros((len(squares), len(squares)), np.uint8)
    for i, (x, y, u, w) in enumerate(squares):
        for a, b in ((x, y), (y, x), (u, w), (w, u)):
            for z in near[b]:
                pair = (min(a, z), max(a, z))
                if pair in index:
                    T[i, index[pair][0]] ^= 1
    return np.array(squares), near, T


def rank_two(M):
    M = np.packbits(M, axis=1)
    r = 0
    for c in range(M.shape[1]):
        for b in range(7, -1, -1):
            hit = np.flatnonzero(M[r:, c] >> b & 1)
            if len(hit) == 0:
                continue
            p = r + hit[0]
            M[[r, p]] = M[[p, r]]
            rows = r + 1 + np.flatnonzero(M[r + 1:, c] >> b & 1)
            M[rows] ^= M[r]
            r += 1
            if r == len(M):
                return r
    return r


def perimeters(A, squares, ball):
    rows = {}
    for j, (x, y, u, w) in enumerate(squares):
        for a, b in ((x, u), (u, y), (y, w), (w, x)):
            if a in ball or b in ball:
                rows.setdefault((min(a, b), max(a, b)), np.zeros(len(squares), np.uint8))[j] ^= 1
    return rank_two(np.array(list(rows.values())))


def binary(name, A):
    squares, near, T = contact(A)
    full = rank_two(T)
    nilpotent = not ((T.astype(np.int64) @ T) % 2).any()
    seen = set()
    for x in range(len(A)):
        ball = {x} | set(map(int, near[x]))
        rows = np.isin(squares, list(ball)).any(axis=1)
        size = int(rows.sum())
        seen.add((size, size - rank_two(T[rows]), perimeters(A, squares, ball)))
    for size, kernel, edges in sorted(seen):
        print(name, "squares", len(squares), "rank", full, "square zero", nilpotent,
              "local", size, "kernel", kernel, "perimeters", edges, "extra", kernel - edges)


def form(M, squares):
    x, y, u, w = squares.T
    pair = lambda a, b, c, d: M[np.ix_(a, c)] * M[np.ix_(b, d)] + M[np.ix_(a, d)] * M[np.ix_(b, c)]
    return (pair(x, y, x, y) - pair(x, y, u, w) - pair(u, w, x, y) + pair(u, w, u, w)) / 2


def moments(name, A):
    squares, _, near = sister_graphs.squares(A)
    squares = np.array(squares)
    w, U = np.linalg.eigh(A.astype(float))
    K = 0
    for t in sorted(set(np.round(w).astype(int)))[:2]:
        B = U[:, abs(w - t) < 1e-6]
        K = K + form((B @ B.T).astype(np.float32), squares)
    n = len(K)
    square = sum(float((row.astype(float) ** 2).sum()) for row in K)
    print(name, "squares", n, "two moments", round(n - float(np.trace(K, dtype=float)) ** 2 / square, 1))
    local = np.isin(squares, [0, *map(int, near[0])]).any(axis=1)
    a, b = np.flatnonzero(local), np.flatnonzero(~local)
    g, V = np.linalg.eigh(K[np.ix_(a, a)].astype(float))
    keep = g > 1e-4
    W = K[np.ix_(b, a)].astype(float) @ (V[:, keep] / np.sqrt(g[keep]))
    S = K[np.ix_(b, b)].astype(float) - W @ W.T
    rest = len(b) - np.trace(S) ** 2 / (S ** 2).sum()
    print(name, "local", len(a), "kernel", int((~keep).sum()), "after elimination", round((~keep).sum() + rest, 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", nargs="*", type=int)
    options = parser.parse_args()
    binary("Clebsch", clebsch())
    binary("Gewirtz", gewirtz())
    for n in options.graphs:
        moments(f"G{n}", sister_graphs.build(n)[0])
