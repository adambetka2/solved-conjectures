import numpy as np
from flint import fmpq_mat, nmod_mat
from sister_graphs import build


def matrix(a):
    return fmpq_mat(a.tolist())


def basis(c, k):
    n = len(c)
    m = k - 2
    identity = np.eye(n, dtype=np.int64)
    gram = matrix(m * (m * identity + 2 - c - c @ c) - 12)
    walk = matrix(-identity - c)
    powers = []
    seeds = []
    columns = []
    rank = gram.rank()
    for i in range(n):
        v = fmpq_mat([[int(i == j)] for j in range(n)])
        for power in range(rank):
            col = (gram * v).transpose().tolist()[0]
            if fmpq_mat(columns + [col]).rank() == len(columns):
                break
            if power == 0:
                seeds.append(i)
            columns.append(col)
            powers.append((i, power))
            v = walk * v
        if len(columns) == rank:
            break
    a = fmpq_mat(columns)
    return seeds, powers, (a * a.transpose()).solve(a * gram)


def recover(b, c, k, plan, contacts):
    m = k - 2
    seeds, powers, coordinates = plan
    vectors = []
    fringe = matrix(b)
    for i, power in powers:
        if power == 0:
            v = matrix((m * contacts[i] - 2).reshape(-1, 1))
        else:
            v = fringe * v
        vectors.append(v.transpose().tolist()[0])
    z = fmpq_mat(vectors).transpose() * coordinates
    y = (z + matrix(np.full((len(b), len(c)), 2, dtype=int))) / int(m)
    if any(t not in (0, 1) for t in y.entries()):
        raise ValueError("nonbinary incidence")
    y = np.array(y.tolist(), dtype=np.int64)
    return validate(b, c, k, contacts, y)


def validate(b, c, k, contacts, y):
    m = k - 2
    if not all(np.array_equal(y[:, i], col) for i, col in contacts.items()):
        raise ValueError("inconsistent contacts")
    t = np.repeat(np.eye(3, dtype=np.int64), m, axis=1)
    zero = np.zeros((3, len(c)), dtype=np.int64)
    graph = np.block([[1 - np.eye(3, dtype=np.int64), t, zero],
                      [t.T, b, y], [zero.T, y.T, c]])
    if not (np.array_equal(graph, graph.T) and np.all(graph.diagonal() == 0)
            and np.all((graph == 0) | (graph == 1)) and np.all(graph.sum(1) == k)
            and np.all(graph @ graph + graph == m * np.eye(len(graph), dtype=int) + 2)):
        raise ValueError("graph equations failed")
    return y


def binary_recovery(b, c, k, plan, contacts):
    p = 1009
    m = k - 2
    n = len(c)
    seeds, powers, _ = plan
    gram = m * (m * np.eye(n, dtype=int) + 2 - c - c @ c) - 12
    rr, rank = nmod_mat(gram.tolist(), p).rref()
    if rank != len(powers):
        return None
    space = np.array(rr.tolist()[:rank], dtype=np.int64)
    equations = []
    for i, power in powers:
        if i not in contacts:
            continue
        if power == 0:
            probe = np.eye(n, dtype=int)[i]
            value = m * contacts[i] - 2
        else:
            probe = (-probe - c @ probe) % p
            value = (b @ value) % p
        equations.append(np.r_[space @ probe % p, value])
    if not equations:
        return None
    system, r = nmod_mat(np.array(equations).tolist(), p).rref()
    if r != len(equations):
        return None
    rows = np.array(system.tolist(), dtype=np.int64)
    pivots = np.argmax(rows != 0, axis=1)
    if np.any(pivots >= rank):
        return None
    free = np.setdiff1d(np.arange(rank), pivots)
    w = (space[free] - rows[:, free].T @ space[pivots]) % p
    base = ((rows[:, rank:].T @ space[pivots] + 2) * pow(m, -1, p)) % p
    if not len(free):
        return validate(b, c, k, contacts, base)
    a, d = np.triu_indices(len(free))
    products = (w[a] * w[d]) % p
    lifted, count = nmod_mat(products.tolist(), p).rref()
    if n - count < len(free):
        return None
    red = np.array(lifted.tolist()[:count], dtype=np.int64)
    lead = np.argmax(red != 0, axis=1)
    keep = np.setdiff1d(np.arange(n), lead)
    indices = []
    answer = []
    for u, row in enumerate(base):
        linear = np.vstack(((2 * row - 1) * w, row - row * row)) % p
        reduced = (linear[:, keep] - linear[:, lead] @ red[:, keep]) % p
        solution, size = nmod_mat(reduced.T.tolist(), p).rref()
        if size != len(free):
            continue
        values = np.array(solution.tolist()[:size], dtype=np.int64)
        if not np.array_equal(values[:, :-1], np.eye(size, dtype=int)):
            continue
        indices.append(u)
        answer.append((row + values[:, -1] @ w) % p)
    if not indices:
        return None
    tests = np.eye(len(b), dtype=int)[indices]
    images = np.array(answer) * m - 2
    left = tests
    right = images
    while True:
        rr, size = nmod_mat(np.hstack((left, right)).tolist(), p).rref()
        table = np.array(rr.tolist()[:size], dtype=np.int64)
        if size == len(b):
            if not np.array_equal(table[:, :size], np.eye(size, dtype=int)):
                return None
            y = ((table[:, size:] + 2) * pow(m, -1, p)) % p
            return validate(b, c, k, contacts, y)
        if size < len(left):
            left, right = table[:, :len(b)], table[:, len(b):]
        tests = (tests @ b) % p
        images = (-images - images @ c) % p
        extended = np.vstack((left, tests))
        if nmod_mat(extended.tolist(), p).rank() <= size:
            return None
        left = extended
        right = np.vstack((right, images))


def check(index):
    a = build(index)[0]
    k = int(a[0].sum())
    j = np.flatnonzero(a[0])[0]
    triangle = [0, j, np.flatnonzero(a[0] * a[j])[0]]
    sites = np.arange(len(a))
    outside = ~np.isin(sites, triangle)
    wings = np.concatenate([sites[outside & (a[i] == 1)] for i in triangle])
    exterior = sites[outside & (a[triangle].sum(0) == 0)]
    b = a[np.ix_(wings, wings)]
    c = a[np.ix_(exterior, exterior)]
    y = a[np.ix_(wings, exterior)]
    plan = basis(c, k)
    seeds, powers, _ = plan
    recovered = recover(b, c, k, plan, {i: y[:, i] for i in seeds})
    assert np.array_equal(recovered, y)
    for count in range(1, len(seeds) + 1):
        inputs = {i: y[:, i] for i in seeds[:count]}
        result = binary_recovery(b, c, k, plan, inputs)
        if result is not None:
            assert np.array_equal(result, y)
            print(index, int(j), int(triangle[2]), len(powers), len(seeds), count,
                  len(powers) - sum(i in inputs for i, _ in powers), flush=True)
            return
    raise ValueError("no modular reconstruction")


if __name__ == "__main__":
    for index in range(1, 9):
        check(index)
