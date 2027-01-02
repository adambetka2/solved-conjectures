import argparse
import json
import re
import sys
from math import comb

import numpy as np
import sister_graphs as examples
from flint import nmod_mat
from scipy.sparse import coo_matrix, eye as sparse_eye, kron
from square_residues import basis, ternary_rank


def plane_voltage(x):
    directions = [d for d in examples.DP if examples.Bf(x, d) == 0]
    relation = basis(np.array(directions).T).astype(np.int64)
    assert relation.shape == (4, 1) and np.all(relation)
    signs = relation[:, 0]
    voltage = -signs @ np.array([examples.c[d] for d in directions])
    values = {d: int(s * voltage % 3) for d, s in zip(directions, signs)}
    return values | {examples.ng(d): -v % 3 for d, v in values.items()}


def fixed_graph(index):
    if index == 2:
        shifts = {x: plane_voltage(x) if examples.Q(x) else {} for x in examples.V4}
        return examples.cover(lambda x, d: examples.c[d] + shifts[x].get(d, 0))
    if index == 4:
        z = examples.F("0011")
        shifts = plane_voltage(z)
        return examples.cover(
            lambda x, d: (
                examples.c[d] - (shifts.get(d, 0) if examples.Bf(x, z) != 1 else 0)
            )
        )
    return examples.build(index)[0]


def compose(p, q):
    return np.take_along_axis(p, q, axis=1)


def trace(p):
    return int(np.count_nonzero(p == np.arange(p.shape[1])))


def cyclic_transport(nbr, common, x, y, z):
    n, d = nbr.shape
    position = np.zeros((n, n), dtype=np.int64)
    position[x, y] = np.arange(len(x))
    u = nbr[x]
    v = np.where(
        u == y[:, None],
        z[:, None],
        np.where(u == z[:, None], x[:, None], common[u, y[:, None]] - x[:, None]),
    )
    assert np.array_equal(np.sort(v, axis=1), nbr[y])
    moves = position[y[:, None], v] % d
    mate = (position[x, z] % d).reshape(n, d)
    around = compose(moves[position[z, x]], compose(moves[position[y, z]], moves))
    across = compose(mate[x], compose(moves[position[y, x]], compose(mate[y], moves)))
    triangles = around[(x < y) & (y < z)]
    edges = across[x < y]
    fixed = trace(triangles) - 2 * len(triangles)
    assert trace(edges) - 2 * len(edges) == 3 * fixed
    assert fixed % 2 == 0
    return fixed // 2, trace(compose(triangles, triangles)) - trace(triangles)


def pair_moment(a, nbr, x, y, lines, count):
    n, d = nbr.shape
    u = nbr[y]
    keep = (x[:, None] < u) & (a[x[:, None], u] == 0)
    row, col = np.where(keep)
    i, j, k = x[row], y[row], u[row, col]
    sides = np.column_stack((lines[i, j], lines[j, k]))
    rows = np.repeat(n * i + k, 2)
    incidence = coo_matrix(
        (np.ones(len(rows), dtype=np.int64), (rows, sides.ravel())),
        shape=(n * n, count),
    ).tocsr()
    gram = (incidence.T @ incidence).toarray()
    assert np.all(gram % 2 == 0)
    gram //= 2
    assert np.all(gram.diagonal() == 3 * (d - 2))
    moment = int((gram * gram).sum())
    base = 9 * count * (d - 2) ** 2 + 48 * count * (d // 2 - 1) + n * (n - d - 1)
    assert (moment - base) % 12 == 0
    return moment, (moment - base) // 12, incidence


def label_defects(a, incidence):
    labels = basis(incidence).T.astype(np.int64)
    near = labels[:, :, None] + labels[:, None, :]
    center = (a * labels[:, None, :]) @ a
    defects = (near - center) * (1 - np.eye(len(a), dtype=np.int64) - a)
    left = a @ defects
    right = defects @ a
    far = (labels[:, None, :] - labels[:, :, None]) * (1 - a)
    assert np.all((left + right + defects) % 3 == 0)
    assert np.all((left - right - (a[0].sum() - 4) * far) % 3 == 0)
    i, j = np.where(np.triu(1 - a, 1))
    flat = basis(defects[:, i, j].T).shape[1]
    return len(labels), flat, len(labels) - flat


def nullity_at_three(matrix):
    residues = ((matrix + 1) % 3 - 1).astype(np.int8)
    kernel = ternary_rank(residues, kernel=True).astype(np.int16)
    assert np.all((matrix @ kernel) % 3 == 0)
    return kernel.shape[1]


def complement_moment(a, h, inc, moment, prisms):
    n = h.shape[1]
    d = int(a[0].sum())
    i, j = np.where(np.triu(1 - a, 1))
    sides = inc[i * n + j, :]
    w = h.T[i] + h.T[j] - sides.toarray().astype(np.int16)
    assert np.all((w == 0) | (w == 1))
    assert np.all(w.sum(axis=1) == d - 4)
    sparse = coo_matrix(w).tocsr()
    gram = (sparse.T @ sparse).toarray().astype(np.int64)
    dual = int((gram * gram).sum())
    count = h.shape[0]
    squares = len(i) // 2
    other = d // 2 - 1
    meets = 3 * other
    disjoint = count * (count - 1 - meets) // 2
    joins = n * d // 2 * other**2
    entry = 2 * (other - 1) * (other - 2)
    base = count * (9 * (n - 3 * d + 3) ** 2 + meets * entry**2)
    base += 2 * (81 * disjoint - 65 * joins + 100 * squares)
    assert dual == base - 72 * prisms
    assert dual + 6 * moment == {9: 3672, 243: 866212380}[n]
    membership = coo_matrix(h.astype(np.int64)).tocsr()
    correction = (entry + 3) * membership - 5 * (membership @ coo_matrix(a))
    assert np.array_equal(
        gram - (sides.T @ sides).toarray(), 9 + (correction @ membership.T).toarray()
    )
    test = sides @ membership
    compressed = (test.T @ test).toarray()
    assert compressed.trace() == 2 * 20 * squares
    assert (compressed * a).sum() == 2 * (64 * squares + 6 * prisms)
    return dual, nullity_at_three(w), nullity_at_three(sparse @ h)


def measure(a):
    n = len(a)
    d = int(a[0].sum())
    assert np.array_equal(a, a.T)
    assert np.array_equal(a @ a + a, (d - 2) * np.eye(n, dtype=np.int64) + 2)
    x, y = np.nonzero(a)
    nbr = y.reshape(n, d)
    common = (a * np.arange(n)) @ a
    z = common[x, y]
    points, line = np.unique(
        np.sort(np.column_stack((x, y, z)), axis=1), axis=0, return_inverse=True
    )
    lines = np.full((n, n), -1, dtype=np.int64)
    lines[x, y] = line.ravel()
    moment, count, inc = pair_moment(a, nbr, x, y, lines, len(points))
    prisms, extra = cyclic_transport(nbr, common, x, y, z)
    assert count == prisms
    h = np.zeros((len(points), n), dtype=np.int16)
    h[np.arange(len(points))[:, None], points] = 1
    return (
        n,
        moment,
        prisms,
        extra,
        *label_defects(a, h),
        *complement_moment(a, h, inc, moment, prisms),
    )


def rooted_section(a):
    assert a.shape == (243, 243)
    assert np.array_equal(a, a.T) and not a.diagonal().any()
    assert np.array_equal(a @ a + a, 20 * np.eye(243, dtype=np.int64) + 2)
    nbr = np.flatnonzero(a[0])
    i, j = np.nonzero(np.triu(a[np.ix_(nbr, nbr)], 1))
    pairs = nbr[np.column_stack((i, j))]
    assert pairs.shape == (11, 2)
    first = pairs[:7].ravel()
    second = np.flatnonzero((a[0] == 0) & (a[:, first].sum(axis=1) == 2))
    assert len(second) == 84
    kept = np.r_[0, first, second]
    dropped = np.setdiff1d(np.arange(243), kept)
    h = a[np.ix_(kept, kept)]
    cross = a[np.ix_(kept, dropped)]
    defects = cross @ cross.T - 8 * np.eye(99, dtype=np.int64)
    assert np.array_equal(h @ h + h + defects, 12 * np.eye(99, dtype=np.int64) + 2)
    assert not defects[0].any() and not defects[:15, :15].any()
    assert (defects >= 0).all()
    degrees = h.sum(axis=1)
    assert (degrees[:15] == 14).all() and (degrees <= 14).all()
    n = h[1:15, 15:]
    assert (n.sum(axis=0) == 2).all() and (n.sum(axis=1) == 12).all()
    supports = n.reshape(7, 2, 84).sum(axis=1)
    assert supports.max() == 1
    overlap = supports.T @ supports
    x = h[15:, 15:]
    equal, intersecting, disjoint = (int(x[overlap == t].sum()) // 2 for t in (2, 1, 0))
    reversal = ((overlap == 2) & (n.T @ n == 0)).astype(np.int64)
    assert np.array_equal(reversal @ reversal, np.eye(84, dtype=np.int64))
    unpaired = int((x * (1 - reversal @ x @ reversal))[overlap == 0].sum()) // 2
    edges = int(h.sum()) // 2
    assert edges == 189 + equal + intersecting + disjoint
    triangles = int(np.trace(h @ h @ h)) // 6
    return edges, triangles, equal, intersecting, disjoint, unpaired, 693 - edges


def steiner_frame(stream):
    match = re.search(r"\bblocks\s*:=\s*(\[\s*\[[\d,\s\[\]]*?\]\s*\])", stream.read(16384))
    if not match:
        raise ValueError("Expected the first design in GAP DESIGN format")
    points = np.array(json.loads(match[1]), dtype=np.int64) - 1
    assert points.shape == (99, 5) and points.min() == 0 and points.max() == 44
    n = np.zeros((45, 99), dtype=np.int64)
    n[points, np.arange(99)[:, None]] = 1
    assert np.array_equal(n @ n.T, 10 * np.eye(45, dtype=np.int64) + 1)
    eye = np.eye(99, dtype=np.int64)
    b = 4 * eye + 1 - n.T @ n
    assert np.array_equal(b @ b + 2 * b, 24 * eye + 24)
    gram = np.ones((100, 100), dtype=np.int64)
    gram[0, 0] = 9
    gram[1:, 1:] += 8 * eye - 2 * b
    assert np.array_equal(gram @ gram, 20 * gram)
    assert gram.trace() == 20 * 45
    print("real frame size and rank", len(gram), int(gram.trace()) // 20)
    y = 7 * b + 2 * (eye - 1)
    assert np.array_equal(y @ y + 10 * y, 100 * (12 * eye + 2))
    assert (y.sum(axis=1) == 140).all() and not y.diagonal().any()
    u = np.zeros(99, dtype=np.int64)
    u[np.flatnonzero(n[0])[:4]] = (1, 1, -1, -1)
    q = 2 * eye - np.outer(u, u)
    z = q @ y @ q
    assert np.array_equal(q @ q, 4 * eye)
    assert (z.sum(axis=1) == 560).all() and not z.diagonal().any()
    assert np.array_equal(z @ z + 40 * z, 1600 * (12 * eye + 2))
    for matrix, scale in ((y, 10), (z, 40)):
        values, counts = np.unique(matrix[np.triu_indices(99, 1)], return_counts=True)
        pairs = dict(zip(values.tolist(), counts.tolist()))
        print(f"scale {scale}, unordered off-diagonal counts", pairs)


def signed_dimensions(a, lam):
    n = len(a)
    d = int(a[0].sum())
    eye = np.eye(n, dtype=np.int64)
    assert np.array_equal(a, a.T) and not a.diagonal().any()
    assert np.array_equal(a @ a + (2 - lam) * a, (d - 2) * eye + 2)
    x, y, u, v = np.asarray(examples.squares(a)[0]).T
    s = len(x)
    assert 4 * s == n * (n - d - 1) and not a[u, v].any()
    b, moves, second, vectors = square_operators(a, x, y, u, v)
    original = moves + b
    shifted = moves + (2 - lam) * b
    i, j = np.triu_indices(n)
    representatives = i * n + j
    values = (shifted.tocsr()[representatives].toarray() % 3).tolist()
    assert not np.any((shifted @ vectors) % 3)
    assert not np.any(((second - b) @ vectors) % 3)
    surviving = (original @ vectors)[representatives] % 3
    original_rank = nmod_mat(surviving.tolist(), 3).rank() if surviving.size else 0
    return (
        s,
        vectors.shape[1],
        s - nmod_mat(values, 3).rank(),
        vectors.shape[1] - original_rank,
    )


def square_operators(a, x, y, u, v):
    n = len(a)
    s = len(x)
    eye = np.eye(n, dtype=np.int64)
    row = np.r_[n * x + y, n * y + x, n * u + v, n * v + u]
    b = coo_matrix(
        (np.repeat([1, 1, -1, -1], s), (row, np.tile(np.arange(s), 4))),
        shape=(n * n, s),
    ).tocsr()
    left = kron(coo_matrix(a), eye, format="csr")
    right = kron(eye, coo_matrix(a), format="csr")
    comm = left - right
    second = comm @ (comm @ b)
    fixed = second.T @ second - 4 * sparse_eye(s, dtype=np.int64)
    moves = (left + right) @ b

    return b, moves, second, basis(fixed.toarray()).astype(np.int64)


def cube_dimensions(d, folded):
    n = 2 ** (d - int(folded))
    steps = [1 << i for i in range(d - int(folded))]
    if folded:
        steps.append(n - 1)
    words = np.arange(n)
    a = np.isin(words[:, None] ^ words, steps).astype(np.int64)
    common = a @ a
    x, y = np.where(np.triu(common == 2, 1))
    u, v = np.nonzero(a[x] * a[y])[1].reshape(-1, 2).T
    keep = x < u
    b, moves, second, vectors = square_operators(a, x[keep], y[keep], u[keep], v[keep])
    assert 4 * b.shape[1] == n * comb(d, 2)

    def intersection(matrix):
        z = (matrix @ vectors) % 3
        z = z[z.any(axis=1)]
        return vectors.shape[1] - (nmod_mat(z.tolist(), 3).rank() if z.size else 0)

    fixed = exact = 0
    for k in range(3, d + 1):
        if folded and k % 2:
            continue
        f = k * (k - 3) // 2 if k % 3 == 2 else k - 1
        g = k - 1 + int(k == 5)
        if folded and d == k == 6:
            f = g = 14
        fixed += comb(d, k) * f
        exact += comb(d, k) * g
    result = vectors.shape[1], intersection(second - b), intersection(moves + 2 * b)
    assert result == (fixed, exact, 15 if folded and d == 5 else 0)
    return b.shape[1], *result


def check_cubes():
    print("graph squares fixed fixed_D2 fixed_K2")
    for d in range(2, 7):
        print(f"Q{d}", *cube_dimensions(d, False))
    for d in range(5, 8):
        print(f"F{d}", *cube_dimensions(d, True))


def ternary_examples():
    print("graph squares fixed shifted original_fixed")
    x = np.arange(16)
    folded = np.isin(x[:, None] ^ x, [1, 2, 4, 8, 15]).astype(np.int64)
    test = signed_dimensions(folded, 0)
    print("folded5", *test)
    assert test == (40, 15, 15, 0)
    for q in (4, 5, 6, 7, 8):
        eye = np.eye(q, dtype=np.int64)
        a = np.kron(1 - eye, eye) + np.kron(eye, 1 - eye)
        result = signed_dimensions(a, q - 2)
        print(f"grid{q}", *result)
        assert result[3] == 0
        if q % 3:
            assert result[1:3] == ((q - 1) ** 2 * (q - 2),) * 2
        else:
            assert result[1] == 0


def main():
    parser = argparse.ArgumentParser()
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--sections", action="store_true")
    options.add_argument("--steiner", action="store_true")
    options.add_argument("--fixed", action="store_true")
    options.add_argument("--cubes", action="store_true")
    args = parser.parse_args()
    if args.cubes:
        check_cubes()
        return
    if args.fixed:
        ternary_examples()
        return
    if args.steiner:
        steiner_frame(sys.stdin)
        return
    if args.sections:
        print("graph edges triangles equal intersecting disjoint unpaired deficit")
        for number in range(1, 9):
            print(number, *rooted_section(fixed_graph(number)))
        return
    print(
        "graph n moment prisms extra_fixed_on_second_turn labels flat defect_rank dual null_W null_WH"
    )
    for number in range(9):
        print(number, *measure(fixed_graph(number)))


if __name__ == "__main__":
    main()
