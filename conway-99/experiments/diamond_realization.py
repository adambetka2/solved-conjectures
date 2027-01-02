import numpy as np
from flint import fmpz_mat, fmpz_poly


def product(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


def difference(x, y):
    return (x % 3 - y % 3) % 3 + 3 * ((x // 3 - y // 3) % 3)


def line_neighborhood():
    x = np.arange(6, dtype=np.int64)
    m = product(x[:, None], product(x, x)[None, :])
    delta = difference(m, m.T)
    z = np.arange(9)
    shift = difference(z[None, :], z[:, None])
    blocks = delta[:, :, None, None] == shift
    lift = blocks.transpose(0, 2, 1, 3).reshape(54, 54).astype(np.int64)
    lift -= np.eye(54, dtype=np.int64)
    base = np.ones((6, 6), dtype=np.int64) - np.eye(6, dtype=np.int64)
    arms = (x[:, None] == np.arange(270) // 45).astype(np.int64)
    i = np.eye(5, dtype=np.int64)
    outer = np.kron(lift, i) + np.kron(np.eye(54, dtype=np.int64), 1 - i)
    return np.block([[base, arms], [arms.T, outer]]), delta


def character_polynomials(delta):
    w = np.array([[[1, 0], [0, 1]], [[0, -1], [1, -1]], [[-1, 1], [-1, 0]]])
    x = fmpz_poly([0, 1])
    a = x**3 - 3 * x**2 + 1
    b = x**3 + 3 * x**2 - 6 * x
    c = x**2 + 2 * x - 2
    for u, v, p in (
        (1, 0, a * (b + 1)),
        (0, 1, (x**2 - 4 * x + 1) * c**2),
        (1, 1, a * (b - 17)),
        (1, -1, a * (b - 17)),
    ):
        exponent = (u * (delta % 3) + v * (delta // 3)) % 3
        h = w[exponent].transpose(0, 2, 1, 3).reshape(12, 12) - np.eye(12, dtype=np.int64)
        assert fmpz_mat(h.tolist()).charpoly() == p**2
        print((u, v), p)


def check_neighborhood(h):
    assert h.shape == (276, 276) and np.array_equal(h, h.T)
    assert not h.diagonal().any() and np.isin(h, [0, 1]).all()
    assert np.array_equal(h.sum(axis=1), np.repeat([50, 10], [6, 270]))
    assert h.sum() == 3000
    common = h @ h
    defect = 48 * np.eye(276, dtype=np.int64) + 2 * h + 2 - common
    assert not defect[:6].any() and defect.min() == 0
    assert np.array_equal(defect.sum(axis=1), np.repeat([0, 480], [6, 270]))
    edges = np.triu(h == 1, 1)
    assert np.count_nonzero(common[edges] == 4) == 825
    assert np.count_nonzero(common[edges] == 0) == 675
    assert not np.any((h @ h * (1 - h) > 2) & ~np.eye(len(h), dtype=bool))
    for row in h:
        local = h[np.ix_(row > 0, row > 0)]
        assert not np.any((local @ local > 0) & (local == 0) & ~np.eye(len(local), dtype=bool))
    g = defect[6:, 6:]
    assert fmpz_mat(g.tolist()).rank() == 265
    counts = dict(zip(*[a.tolist() for a in np.unique(g, return_counts=True)]))
    print("order", len(h), "edges", int(h.sum() // 2), "required Gram entries", counts)
    return g


def real_completion(h, g):
    arms = h[6:, 6:]
    centered = arms + np.kron(np.eye(6), np.ones((45, 45)))
    values, vectors = np.linalg.eigh(centered)
    values, vectors = values[:264], vectors[:, :264]
    assert np.allclose(vectors.reshape(6, 45, 264).sum(axis=1), 0)
    assert np.allclose(values[::2], values[1::2])
    assert values.min() > -6 and values.max() < 8
    j = np.arange(900)
    phases = 2 * np.pi * j[:, None] * np.arange(1, 450) / 900
    waves = np.stack((np.cos(phases), np.sin(phases)), axis=2).reshape(900, 898) / np.sqrt(450)
    moving = waves[:, :264]
    cross = (vectors * np.sqrt((8 - values) * (values + 6))) @ moving.T + 2 / 45
    assert np.allclose(cross @ cross.T, g)
    extra = waves[:, 264:494]
    far = (moving * (8 - values)) @ moving.T + 14 * extra @ extra.T
    far += 44 / 900 - 6 * np.eye(900)
    b = np.vstack((np.zeros((6, 900)), cross))
    return np.block([[h, b], [b.T, far]])


def main():
    h, delta = line_neighborhood()
    character_polynomials(delta)
    g = check_neighborhood(h)
    a = real_completion(h, g)
    err = np.max(np.abs(a @ a - 2 * a - 48 * np.eye(1176) - 2))
    assert np.allclose(a, a.T) and np.allclose(a.diagonal(), 0)
    assert np.allclose(a.sum(axis=1), 50) and err < 1e-9
    assert np.min(a) < 0
    print("real completion residual", float(err), "minimum entry", float(np.min(a)))


if __name__ == "__main__":
    main()
