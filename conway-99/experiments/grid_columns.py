import argparse
from pathlib import Path

import numpy as np


def grid_columns():
    p, q, r, s, t, u, v, w, z = range(9)
    shifts = {
        (p, t): (1, 4), (p, w): (2, 8), (p, u): (3, 4), (p, z): (-3, -1),
        (q, s): (1, 4), (q, v): (3, 7), (q, u): (0, 2), (q, z): (0, 1)
    }
    ports = {
        (r, s): (2, 2), (r, t): (4, 4), (r, v): (1, 1), (r, w): (3, 1),
        (s, w): (1, 3), (s, z): (4, 4), (t, v): (2, 2), (t, z): (1, 3),
        (u, v): (3, 3), (u, w): (4, 2)
    }
    a = np.zeros((99, 99), dtype=np.int64)
    labels = np.arange(10)
    fibres = np.arange(9, 99).reshape(9, 10)
    for i, f in enumerate(fibres):
        a[i, f] = a[f, i] = 1
        a[f, f[(labels+5) % 10]] = 1
        for j in range(i+1, 9):
            g = fibres[j]
            if i // 3 == j // 3 or i % 3 == j % 3:
                a[i, j] = a[j, i] = 1
                a[f, g] = a[g, f] = 1
            elif (i, j) in shifts:
                for h in shifts[i, j]:
                    a[f, g[(labels+h) % 10]] = a[g[(labels+h) % 10], f] = 1
            else:
                d, e = ports[i, j]
                slope = {(3, 1): 7, (1, 3): 3, (4, 2): 3}.get((d, e), 1)
                for h in (0, e):
                    k = g[(slope*labels+h) % 10]
                    a[f, k] = a[k, f] = 1
    order = np.r_[0:6, 29:99, 6:9, 9:29]
    return a[np.ix_(order, order)]


def certificate():
    rows = np.eye(76, dtype=np.int64)
    units = rows[[3, 4, 5]]
    def part(i):
        return rows[6+10*(i-2):16+10*(i-2)]
    def shift(v, n):
        return np.roll(v, -n, axis=0)
    pairs = part(2)
    second = part(7)-units[1]-pairs
    third = part(6)-units[0]-shift(pairs, 3)-shift(pairs, -3)
    adjacent = -shift(third, 4)-shift(third, 7)
    first = second-shift(adjacent, 1)-shift(adjacent, -2)+adjacent+shift(adjacent, -1)
    return np.vstack([units, first, pairs-first])


def extra_column():
    v = np.ones(99, dtype=np.int64)
    v[6] = 0
    v[[2, 79, 89, 15, 18, 24, 33, 34, 42, 54, 55, 59, 65, 69]] = -1
    return v


def check(output=None):
    a = grid_columns()
    d = a[:76, 76:]
    left = certificate()
    words = 1 - np.eye(99, dtype=np.int64) - 2*a
    gram = words.T @ words - 49*(np.eye(99, dtype=np.int64)+1)
    err = a @ a+a-12*np.eye(99, dtype=np.int64)-2
    assert (a == a.T).all() and not np.diag(a).any() and (a.sum(axis=0) == 14).all()
    assert np.array_equal(gram, 4*err)
    assert not err[:6].any() and not err[76:79].any()
    assert not err[76:, 76:].any()
    assert all(not err[i:i+10, i:i+10].any() for i in range(6, 76, 10))
    assert np.array_equal(left @ d, np.eye(23, dtype=np.int64))
    assert np.triu(d@d.T, 1).max() == 2
    assert np.array_equal(np.flatnonzero(a[6]*a[16]), [26, 36, 46, 56, 66, 79])
    assert a[6, 16] == 1 and words[:, 6] @ words[:, 16] == 69
    seed = words[:, np.r_[0:6, 76:99]]
    assert np.array_equal(seed.T @ seed, 49*(np.eye(29, dtype=np.int64)+1))
    extension = np.column_stack((seed, extra_column()))
    assert np.array_equal(extension.T @ extension, 49*(np.eye(30, dtype=np.int64)+1))
    print("integral identity", (left @ d).shape, "compatible columns", extension.shape[1])
    print("failed pairs in the trial", np.count_nonzero(gram[:76, :76])//2)
    if output is not None:
        output.mkdir(parents=True, exist_ok=True)
        for name, matrix in (("grid_incidence", d), ("grid_inverse", left), ("grid_seed", seed),
                             ("grid_extension", extension), ("grid_failed", words[:, :76])):
            np.savetxt(output/(name + ".csv"), matrix, delimiter=",", fmt="%d")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    check(parser.parse_args().output)
