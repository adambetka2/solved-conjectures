import itertools
import math
import sys

sys.setrecursionlimit(10000)

SUBS = [(3, 6), (1, 2), (4, 8), (5, 7)]
PAIRS = [(0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]


def add9(g, h):
    return ((g // 3 + h // 3) % 3) * 3 + (g % 3 + h % 3) % 3


def neg9(g):
    return ((3 - g // 3) % 3) * 3 + (3 - g % 3) % 3


def translation_bundles(types):
    T = []
    for t in types:
        row = [0] * 9
        for s in PAIRS[t]:
            for g in SUBS[s]:
                row[g] = 1
        T.append(row)
    d = [[0] * 11 for _ in range(11)]
    known = [[a == 0 or b == 0 for b in range(11)] for a in range(11)]
    order = [(a, b) for a in range(1, 11) for b in range(a + 1, 11)]
    stats = {"nodes": 0, "solutions": 0}

    def pair_ok(a, b):
        if not known[a][b]:
            return True
        cnt = [0] * 9
        missing = 0
        for c in range(11):
            if c == a or c == b:
                continue
            if known[a][c] and known[c][b]:
                cnt[add9(d[a][c], d[c][b])] += 1
            else:
                missing += 1
        need = 0
        for h in range(9):
            if h == d[a][b]:
                r = 1
            else:
                e = add9(h, neg9(d[a][b]))
                r = 2 - T[a][e] - T[b][e]
            if cnt[h] > r:
                return False
            need += r - cnt[h]
        return need == missing

    def rec(k):
        stats["nodes"] += 1
        if k == len(order):
            stats["solutions"] += 1
            return
        a, b = order[k]
        known[a][b] = known[b][a] = True
        for v in range(9):
            d[a][b] = v
            d[b][a] = neg9(v)
            if all(pair_ok(x, y) for x in range(11) for y in range(x + 1, 11)
                   if x in (a, b) or y in (a, b)):
                rec(k + 1)
        known[a][b] = known[b][a] = False

    rec(0)
    return stats


def rank_two(norms):
    n = len(norms)
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = norms[i]
    found = []

    def values(i, j):
        bound = math.isqrt(norms[i] * norms[j])
        return [v for v in range(-bound, 2) if v * v <= norms[i] * norms[j]]

    def rec(i):
        if i == n:
            if all(sum(M[a][k] * M[k][b] for k in range(n)) == 7 * M[a][b]
                   for a in range(n) for b in range(n)):
                found.append([row[:] for row in M])
            return
        cols = list(range(i + 1, n))
        for combo in itertools.product(*[values(i, j) for j in cols]):
            for j, v in zip(cols, combo):
                M[i][j] = v
                M[j][i] = v
            if sum(M[i]) == 0 and sum(x * x for x in M[i]) == 7 * norms[i]:
                rec(i + 1)
        for j in cols:
            M[i][j] = 0
            M[j][i] = 0

    rec(0)
    return len(found)


def main():
    for types in ([0] * 9 + [1, 1], [0] * 8 + [2, 5, 1], [0] * 8 + [3, 4, 1],
                  [0] * 7 + [2, 2, 5, 5], [0] * 7 + [3, 3, 4, 4], [0] * 7 + [2, 3, 4, 5]):
        s = translation_bundles(types)
        print("trace 44, orbit types", types, "nodes", s["nodes"], "solutions", s["solutions"])
    for p0, p1 in ((2, 3), (1, 5), (0, 7)):
        print("trace 30,", p0, "rows of norm 4 and", p1, "of norm 2: matrices", rank_two([4] * p0 + [2] * p1))


if __name__ == "__main__":
    main()
