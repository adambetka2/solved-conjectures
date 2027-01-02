import argparse
from pathlib import Path

import numpy as np

from outer_triangles import triangle_words


def exterior(kind, x, sign):
    return 39 + 12 * (x % 5) + 2 * "PQRSTU".index(kind) + (sign == "-")


def label(wing, axis, sign="+"):
    return 3 + 12 * "ABC".index(wing) + 2 * axis + (sign == "+")


def prescribe(rows, kind, x, sign, wings, contacts):
    index = exterior(kind, x, sign)
    rows[index, [label(*v) for v in wings]] = 1
    rows[index, [exterior(*v) for v in contacts]] = 1
    return index


def wing_columns():
    original = triangle_words()
    rows = np.zeros((99, 99), dtype=np.int64)
    rows[:27] = original[:27]
    rows[37:39] = original[-2:]
    for wing, positive, negative in (("A", "P", "Q"), ("B", "S", "R")):
        rows[[label(wing, 5), label(wing, 5, "-")], 39:] = 0
        for x in range(5):
            for sign in "+-":
                rows[label(wing, 5), exterior(positive, x, sign)] = 1
                rows[label(wing, 5, "-"), exterior(negative, x, sign)] = 1
    for j, alpha, beta in ((1, 1, -1), (2, -1, -1)):
        for sign, mate in (("+", "-"), ("-", "+")):
            rows[label("C", j, sign), [2, label("A", j, sign), label("B", j, sign), label("C", j, mate)]] = 1
        table = (
            (("T", beta), ("U", alpha)),
            (("Q", alpha), ("S", beta)),
            (("P", beta), ("R", alpha)),
            (("P", -beta), ("R", -alpha)),
            (("Q", -alpha), ("S", -beta)),
        )
        for offset, entries in enumerate(table):
            for kind, mark in entries:
                for copy, multiplier in (("+", 1), ("-", -1)):
                    sign = "+" if mark * multiplier == 1 else "-"
                    rows[label("C", j, sign), exterior(kind, j + offset, copy)] = 1
    sites = list(range(27)) + [29, 30, 31, 32, 37, 38]
    for x in (0, 2):
        wings = [("A", 5), ("A", x), ("B", (x+1) % 5), ("B", (x-1) % 5), ("C", (x+2) % 5), ("C", (x-2) % 5)]
        contacts = [
            ("P", x+1, "-"), ("S", x+2, "+"), ("T", x, "+"), ("Q", x+3, "+"),
            ("R", x+3, "-"), ("R", x+4, "-"), ("U", x+4, "-"), ("U", x, "-"),
        ]
        sites.append(prescribe(rows, "P", x, "+", wings, contacts))
    wings = [("A", 5, "-"), ("A", 3), ("B", 0), ("B", 1), ("C", 2), ("C", 4)]
    contacts = [
        ("Q", 1, "+"), ("R", 4, "+"), ("U", 3, "-"), ("P", 2, "-"),
        ("S", 2, "-"), ("S", 0, "-"), ("T", 0, "-"), ("T", 3, "-"),
    ]
    sites.append(prescribe(rows, "Q", 3, "-", wings, contacts))
    return (1 - 2*rows[sites] - np.eye(99, dtype=np.int64)[sites]).T


def annihilator():
    w = np.zeros(99, dtype=np.int64)
    w[27:29] = (-20, 26)
    w[33:37] = (181, -163, -91, 67)
    w[39:] = 18
    w[39:51] = (0, -79, -192, -48, -164, -70, -65, -38, 38, -117, -176, -58)
    w[51:63] = (-116, 93, -14, 134, 47, 79, 88, -93, 104, -133, 108, 18)
    w[63:66] = (0, 30, 48)
    w[exterior("Q", 3, "-")] = 0
    return w


def check(words):
    n = words.shape[1]
    assert words.shape == (99, n) and n in (35, 36)
    assert np.isin(words, (-1, 0, 1)).all()
    assert ((words == 0).sum(axis=0) == 1).all()
    holes = (words == 0).argmax(axis=0)
    assert np.unique(holes).size == n
    incidence = (words.T == -1).astype(np.int64)
    block = incidence[:, holes]
    assert np.array_equal(block.T, block) and not block.diagonal().any()
    assert (incidence.sum(axis=1) == 14).all()
    identity = np.eye(n, dtype=np.int64)
    assert np.array_equal(incidence @ incidence.T + block, 12*identity + 2)
    assert np.array_equal(words.T @ words, 49*(identity + 1))
    outside = np.delete(np.arange(99), holes)
    tail = incidence[:, outside]
    overlap = np.triu(tail.T @ tail, 1)
    if n == 36:
        w = annihilator()
        assert not w[holes].any() and np.all(w[outside] != 0)
        assert not (tail @ w[outside]).any()
        assert np.count_nonzero(overlap > 2) == 1
        assert overlap.max() == 3
        pair = [exterior("R", 0, "-"), exterior("T", 2, "+")]
        common = holes[np.all(incidence[:, pair], axis=1)]
        assert set(common) == {label("A", 1, "-"), label("C", 2, "-"), exterior("P", 2, "+")}
    else:
        assert label("C", 2, "-") not in holes and overlap.max() == 2
    print(words.shape, "Gram and contact equations verified, maximum outside overlap", overlap.max())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    words = wing_columns()
    subset = words[:, words[label("C", 2, "-")] != 0]
    for name, matrix in (("wing_columns", words), ("wing_subset", subset)):
        check(matrix)
        if args.output is not None:
            args.output.mkdir(parents=True, exist_ok=True)
            path = args.output / f"{name}.csv"
            np.savetxt(path, matrix, delimiter=",", fmt="%d")
            assert np.array_equal(np.loadtxt(path, dtype=np.int64, delimiter=","), matrix)
            print(path)


if __name__ == "__main__":
    main()
