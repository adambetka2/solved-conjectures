from itertools import combinations, product

import numpy as np


signs = (-1, 1)


def direction(i, s):
    return 1 + 2 * (i % 7) + (s > 0)


def vertex(i, j, a, b):
    return tuple(sorted((direction(i, a), direction(j, b))))


def folded_labels():
    powers = [1]
    for _ in range(6):
        x = powers[-1]
        powers.append((x << 1) ^ (11 if x & 4 else 0))
    labels = [(0,) * 5]
    for x in powers:
        labels.extend([(0, x, x, x, x), (0, 0, 0, x, x)])
    outer = {}
    for i in range(7):
        a, b, p, c, q, r, s = powers[i:] + powers[:i]
        assert c == a ^ b
        j, k = i + 1, i + 3
        for u, v, w in ((a, j, k), (b, k, i), (c, i, j)):
            outer[vertex(v, w, -1, -1)] = a, b, c, u, u
        outer[vertex(i, j, 1, 1)] = a, b, c, 0, 0
        outer[vertex(j, k, 1, 1)] = 0, p, q, r, s
        outer[vertex(k, i, 1, 1)] = 0, c, c, a, a
        outer[vertex(i, k, -1, 1)] = 0, a, a, b, b
        outer[vertex(i, k, 1, -1)] = 0, b, b, c, c
        for u, x, y, h in ((p, i, j, 1), (q, i, j, -1), (r, j, k, 1), (s, j, k, -1)):
            outer[vertex(x, y, h, -h)] = a, b, c, u, u
    labels.extend(outer.values())
    assert len(labels) == len({tuple(sorted(x)) for x in labels}) == 99
    assert all(a ^ b ^ c ^ d ^ e == 0 for a, b, c, d, e in labels)
    return {pair: v for v, pair in enumerate(outer, 15)}


def signed_triangles(index):
    def point(i, j, a, b):
        return index[vertex(i, j, a, b)]

    for i in range(7):
        yield 0, direction(i, 1), direction(i, -1)
        j, k = i + 1, i + 5
        for u, v, w in ((i, j, k), (j, k, i), (k, i, j)):
            for a, b in product(signs, repeat=2):
                yield direction(u, a), point(u, v, a, b), point(u, w, a, a * b)
        k = i + 3
        for a, b in product(signs, repeat=2):
            c = a * b
            yield point(i, j, a, -b), point(j, k, b, -c), point(k, i, c, -a)
        for a, b, c in product(signs, repeat=3):
            yield (
                point(i, j, a, -a * b),
                point(i + 5, i + 2, b, -b * c),
                point(i + 4, i + 6, c, -c * a),
            )
        for h, a, b in product(signs, repeat=3):
            c = a * b
            yield (
                point(i, j, a, h * a),
                point(i + 2, i + 4, b, h * b),
                point(i + 6, i + 3, c, h * c),
            )


def room_triangles(index):
    def point(i, j, a, b):
        return index[vertex(i, j, a, b)]

    for i in range(7):
        yield 0, direction(i, 1), direction(i, -1)
        j, k = i + 1, i + 3
        for u, v, w in ((i, j, k), (j, k, i), (k, i, j)):
            for a, b in product(signs, repeat=2):
                yield direction(u, a), point(u, v, a, b), point(u, w, a, -a * b)
        for d in (1, 2, 4):
            for a, b in product(signs, repeat=2):
                yield (
                    point(i, i + d, a, b),
                    point(i + d, i + 2 * d, -b, a * b),
                    point(i + 3 * d, i + 4 * d, a * b, -a),
                )
        for u, v in product(signs, repeat=2):
            g = point(i + 4, i + 6, u, v)
            yield point(i, j, u, u), point(i + 5, i + 2, u * v, u * v), g
            yield point(i, j, u * v, -u * v), point(i + 5, i + 2, v, -v), g


def check_projection(index, d, c, f8, supports):
    a = np.array([[2, 0], [-1, 0], [-1, 0], [2, 0], [0, 2], [-2, 0], [0, -2]], dtype=np.int64)
    b = np.zeros_like(a)
    b[1:3, 1] = (1, -1)
    z = a @ a.T + 3 * (b @ b.T)
    w = a @ b.T + b @ a.T
    assert not (z % 2).any() and not (w % 2).any()
    z, w = z // 2, w // 2
    odd = np.zeros((84, 21), dtype=np.int64)
    pair = np.zeros_like(odd)
    cells = np.zeros_like(odd)
    for i, t, s, r in product(range(7), range(3), signs, signs):
        j = (i + 2 ** t) % 7
        x = index[vertex(i, j, s, r)] - 15
        odd[x, 7*t+i] = s
        odd[x, 7*((t+1) % 3)+j] = -r
        pair[x, 7*t+i] = s*r
        cells[x, 7*t+i] = 1
    eye = np.eye(84, dtype=np.int64)
    blocks = np.eye(3, dtype=np.int64)
    identity = np.eye(7, dtype=np.int64)
    overlap = supports.T @ supports
    mask = cells @ cells.T
    quotient = c @ mask
    rational = 2 * (3*mask + 1 - overlap - quotient)
    rational += odd @ np.kron(blocks, 7*identity-z) @ odd.T
    rational += 2 * pair @ np.kron(blocks, 1+z) @ pair.T
    radical = -odd @ np.kron(blocks, w) @ odd.T + 2 * pair @ np.kron(blocks, w) @ pair.T
    assert np.array_equal(rational, rational.T) and np.array_equal(radical, radical.T)
    assert np.array_equal(rational @ rational + 3 * (radical @ radical), 56 * rational)
    assert np.array_equal(rational @ radical + radical @ rational, 56 * radical)
    assert not (d @ rational).any() and not (d @ radical).any()
    assert np.trace(rational) == 56*30 and np.trace(radical) == 0
    x, y = f8 - rational, -radical
    assert not x[mask == 1].any() and not y[mask == 1].any()
    assert np.array_equal(x @ cells, 8*c @ cells) and not (y @ cells).any()
    assert np.array_equal(d @ x, 8*(2-d-d[np.arange(14)^1])) and not (d @ y).any()
    assert np.array_equal(x @ x + 3*(y @ y) + 8*x, 64*(12*eye+2-d.T @ d))
    assert not (x @ y + y @ x + 8*y).any()
    i, j = index[vertex(0, 1, 1, 1)] - 15, index[vertex(1, 5, 1, -1)] - 15
    assert (x[i, j], y[i, j]) == (-3, 0)
    print("weighted matrix equations over Q(sqrt(3)) hold, weight on 01++ to 15+-", x[i, j], "/ 8")


def check(construction):
    index = folded_labels()
    triangles = list(construction(index))
    a = np.zeros((99, 99), dtype=np.int64)
    assert len(triangles) == 231
    for t in triangles:
        for x, y in combinations(t, 2):
            assert x != y and not a[x, y]
            a[x, y] = a[y, x] = 1
    assert (a.sum(axis=1) == 14).all()
    assert a[:15].sum() - a[:15, :15].sum() // 2 == 189
    assert all(a[i, x] and a[j, x] for (i, j), x in index.items())
    error = a @ a + a - 12 * np.eye(99, dtype=np.int64) - 2
    assert not error[0].any() and not error[:15, :15].any()
    supports = a[1:15, 15:].reshape(7, 2, 84).sum(axis=1)
    overlap = supports.T @ supports
    c = a[15:, 15:]
    d = a[1:15, 15:]
    signed = d[::2] - d[1::2]
    f8 = 24 * np.eye(84, dtype=np.int64) + 2 - 2*overlap - signed.T @ signed
    assert not c[overlap == 2].any()
    if construction is signed_triangles:
        assert not error[:15].any()
        assert (c @ (overlap == 2)).max() == 2
        excess = np.maximum(error[15:, 15:], 0)
        assert excess[np.triu(overlap == 2, 1)].sum() == 210
        m = f8 - 8*c
        assert not (d @ m).any() and np.trace(m) == 30*56
        assert np.array_equal(m @ m - 56*m, 64 * error[15:, 15:])
        assert np.trace(3*56*(m @ m) - 2*(m @ m @ m)) == 56**3*(30*49+288)//49
    else:
        assert not error[15:, 15:][overlap == 2].any()
        assert not (error[15:, 15:] @ (overlap == 2)).any()
        check_projection(index, d, c, f8, supports)
    print(construction.__name__)
    print("triangles in partition", len(triangles), "edges", a.sum() // 2)
    print("additional triangles", np.trace(a @ a @ a) // 6 - len(triangles))
    print("parent errors", np.count_nonzero(error[1:15, 15:]))
    for shared in (2, 1, 0):
        mask = np.triu(overlap == shared, 1)
        values, counts = np.unique(error[15:, 15:][mask], return_counts=True)
        print("common axes", shared, "errors", dict(zip(values.tolist(), counts.tolist())))
    u, v = (index[vertex(0, 1, s, s)] for s in signs)
    print("opposite pair at 01", int(a[u] @ a[v]), "common neighbours")


def triangle_words():
    rows = np.zeros((39, 99), dtype=np.int64)
    rows[:3, :3] = 1 - np.eye(3, dtype=np.int64)
    for i in range(3):
        rows[i, 3+12*i:15+12*i] = 1
        for j in range(12):
            v = 3 + 12*i + j
            rows[v, i] = 1
            for other in range(3):
                rows[v, 3 + 12*other + (j ^ (i == other))] = 1
    for x in range(5):
        h = (5, x)
        a = ((x+1) % 5, (x-1) % 5)
        b = ((x+2) % 5, (x-2) % 5)
        pairs = (
            (h, a, (1, 1, 1, 1)),
            (h, b, (1, -1, -1, -1)),
            (a, h, (1, 1, -1, -1)),
            (b, h, (1, 1, 1, -1)),
            (a, b, (1, -1, 1, -1)),
            (b, a, (1, -1, -1, 1)),
        )
        for k, (left, right, labels) in enumerate(pairs):
            for e in range(2):
                y = 39 + 12*x + 2*k + e
                for i, j in enumerate(left + right):
                    rows[3 + 12*(i//2) + 2*j + ((labels[i] > 0) ^ e), y] = 1
                for z, alpha, beta in ((0, 1, 1), (1, 1, -1)):
                    marks = ({4: beta, 5: alpha}, {1: alpha, 3: beta},
                             {0: beta, 2: alpha}, {0: -beta, 2: -alpha},
                             {1: -alpha, 3: -beta})
                    mark = marks[(x-z) % 5].get(k)
                    if mark:
                        rows[27 + 2*z + ((mark > 0) ^ e), y] = 1
                if k >= 4:
                    rows[37 + (k == 4), y] = 1
    return rows[np.r_[0:31, 37:39]]


def check_words():
    rows = triangle_words()
    sites = np.r_[0:31, 37:39]
    block = rows[:, sites]
    assert np.array_equal(block, block.T)
    assert (rows.sum(axis=1) == 14).all()
    assert np.array_equal(rows @ rows.T + block, 12*np.eye(33, dtype=np.int64) + 2)
    words = 2*rows - 1 + np.eye(99, dtype=np.int64)[sites]
    assert ((words == 0).sum(axis=1) == 1).all()
    assert ((words == 1).sum(axis=1) == 14).all()
    assert ((words == -1).sum(axis=1) == 84).all()
    assert not ((words @ words.T) % 7).any()
    outside = np.delete(rows, sites, axis=1)
    assert np.triu(outside.T @ outside, 1).max() == 2
    d = rows[3:27, 39:].reshape(2, 6, 2, 60)
    signed = d[:, :, 1] - d[:, :, 0]
    q = np.ones((6, 6), dtype=np.int64)
    q[5, 5] = 0
    q[:5, :5] = np.array([0, 1, -1, -1, 1])[np.subtract.outer(np.arange(5), np.arange(5))]
    assert np.array_equal(q @ q.T, 5*np.eye(6, dtype=np.int64))
    a, b = q @ signed
    assert np.array_equal((a + 2*b)**2, 25*d[0].sum(axis=1))
    assert np.array_equal((2*a - b)**2, 25*d[1].sum(axis=1))
    omit = d[:, 0, :, ::2].sum(axis=(0, 1)) == 0
    m = signed[:, 1:, ::2].reshape(10, 30)[:, omit]
    kernel = np.array([[0, 1, 1, 0, 0, 1, 0, -1, -1, 0],
                       [1, 0, 0, 1, 1, 0, -1, 0, 0, -1]], dtype=np.int64)
    assert not (m @ kernel.T).any()
    print("triangle code", len(words), "words, exact row identities, maximum outside overlap", np.triu(outside.T @ outside, 1).max())


def conference_columns():
    x, y = np.indices((7, 7), dtype=np.int64).reshape(2, 49)
    dx, dy = np.subtract.outer(x, x), np.subtract.outer(y, y)
    positive = sum((dy - m*dx) % 7 == 0 for m in range(4))
    c = np.ones((50, 50), dtype=np.int64)
    c[0, 0] = 0
    c[1:, 1:] = 2*positive - 1 - 7*np.eye(49, dtype=np.int64)
    f = np.r_[1, np.where(y < 4, 1, -1)]
    c *= np.outer(f, f)
    assert np.array_equal(c @ c, 49*np.eye(50, dtype=np.int64))
    assert (c.sum(axis=1) == 7).all()
    words = np.ones((99, 51), dtype=np.int64)
    words[:50, :50] = c
    words[50, 50] = 0
    words[51:54, 50] = -1
    assert ((words == 0).sum(axis=0) == 1).all()
    assert (np.abs(words) <= 1).all()
    assert np.array_equal(words.T @ words, 49*(np.eye(51, dtype=np.int64) + 1))
    return words


if __name__ == "__main__":
    check(signed_triangles)
    check(room_triangles)
    check_words()
    print("conference columns", conference_columns().shape, "exact Gram identity")
