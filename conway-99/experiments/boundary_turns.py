import argparse

import numpy as np

from sister_graphs import build
from square_surfaces import Complex


def insert(pivots, x):
    while x:
        k = x.bit_length()
        if k not in pivots:
            pivots[k] = x
            return
        x ^= pivots[k]


def vector(entries):
    return int.from_bytes(np.packbits(entries, bitorder="little").tobytes(), "little")


def evaluate(index, root, sizes):
    graph = Complex(build(index)[0])
    squares = np.array(graph.squares)
    stars = [vector((squares == v).any(1)) for v in range(graph.v)]
    packed = np.packbits(graph.turning(), axis=1, bitorder="little")
    rows = [int.from_bytes(r, "little") for r in packed]
    n = len(squares)
    degree = len(graph.near[root])
    selected = set()
    seen = set()
    edges, turns = {}, {}
    adj = np.zeros(graph.v, int)
    v = root
    predicted = 0
    for step in range(1, max(sizes) + 1):
        if 2 <= step <= degree + 1:
            v = graph.near[root][step - 2]
        if step > degree + 1:
            v = min(
                (i for i in range(graph.v) if i not in selected), key=adj.__getitem__
            )
        predicted += stars[v].bit_count() - step + 1 - (degree - 3) * int(adj[v])
        for w in graph.near[v]:
            if w not in selected:
                insert(edges, stars[v] & stars[w])
        selected.add(v)
        adj += graph.a[v]
        for j in np.flatnonzero((squares == v).any(1)):
            if j not in seen:
                insert(turns, rows[j])
                seen.add(j)
        if step not in sizes:
            continue
        centers = [i for i in selected if adj[i] == degree]
        automatic = edges.copy()
        for i in centers:
            kernel = stars[i]
            for j in graph.near[i]:
                kernel ^= stars[j]
            image = 0
            x = kernel
            while x:
                k = x.bit_length() - 1
                image ^= rows[k]
                x ^= 1 << k
            assert not image
            insert(automatic, kernel)
        relations = len(seen) - len(turns)
        assert relations >= len(automatic) and predicted <= len(seen) <= n
        interior = sum(int(adj[i]) for i in selected) // 2
        floor = predicted - ((degree - 1) * step - interior)
        print(
            index,
            step,
            interior,
            len(seen),
            len(edges),
            len(automatic) - len(edges),
            relations - len(automatic),
            len(turns),
            floor,
            flush=True,
        )


def solutions(equations, size):
    free = []
    cols = []
    for i in range(size):
        if i + 1 not in equations:
            cols.append(1 << len(free))
            free.append(i)
            continue
        row = equations[i + 1] ^ (1 << i)
        val = 0
        while row:
            j = row.bit_length() - 1
            val ^= cols[j]
            row ^= 1 << j
        cols.append(val)
    return free, cols


def split_data(index, graph, equations, active, wings, line, outside, perimeters):
    corners = np.array(graph.squares)
    chosen = np.flatnonzero(active)
    free, cols = solutions(equations, len(chosen))
    free_squares = corners[chosen[free]]
    width = len(free)
    incident = [vector((corners == x).any(1)) for x in range(graph.v)]
    entries = [vector((free_squares == x).any(1)) for x in range(graph.v)]
    off = vector(~active)
    patch = {}
    for a, b in graph.edges:
        if outside[a] and outside[b]:
            continue
        z = incident[a] & incident[b] & off
        insert(patch, (z << width) ^ (entries[a] & entries[b]))
    code = {i: row for i, row in patch.items() if i <= width}
    assert len(code) == perimeters
    basis, images = solutions(code, width)
    extra = [
        sum(1 << i for i, z in enumerate(images) if (z >> j) & 1)
        for j in range(len(basis))
    ]
    assert len(extra) == width - perimeters

    def residual(rows):
        table = {}
        for r in rows:
            insert(table, int(r))
        rank = len(table)
        for x in extra:
            insert(table, x)
        return width - rank, len(table) - rank

    n = graph.v
    x = np.zeros((n, n), dtype=object)
    for (a, b, c, d), z in zip(corners[chosen], cols):
        x[a, b] = x[b, a] = x[c, d] = x[d, c] = z

    def multiply(x):
        return np.array(
            [np.bitwise_xor.reduce(x[u], axis=0) for u in graph.near], dtype=object
        )

    y = multiply(x)
    m = y ^ y.T
    z = x ^ m
    w = multiply(m)
    assert not (w ^ w.T ^ m).any()
    assert not np.diagonal(m).any()
    assert not m[graph.a.astype(bool)].any()
    assert not (m[corners[:, 0], corners[:, 1]] ^ m[corners[:, 2], corners[:, 3]]).any()
    i, j = corners[:, 0], corners[:, 1]
    u = np.flatnonzero(wings.any(0))
    o = np.flatnonzero(outside)
    e = graph.a.astype(bool)
    flags = np.ix_(u, o)
    cross = e[flags]
    ray = y[flags][cross].tolist()
    outer = outside[corners].all(1)
    tips = m[line].ravel().tolist()
    port = []
    for wing in wings:
        port.extend(np.bitwise_xor.reduce((y[wing] * e[wing])[:, o], axis=0).tolist())
    groups = {
        "commuting": m[i, j],
        "mixed": z[i, j],
        "columns": tips,
        "outer": m[i[outer], j[outer]],
        "fringe": m[np.ix_(u, u)].ravel(),
        "inactive": m[i[~active], j[~active]],
        "flags": ray,
        "sums": port,
        "sums_columns": port + tips,
        "flags_columns": ray + tips,
        "edge": y[e],
        "mixed_edge": w[e],
        "commuting_edge": (w ^ y)[e],
        "edge_columns": y[e].tolist() + tips,
        "flags_outer": ray + m[i[outer], j[outer]].tolist(),
        "flags_fringe": ray + m[np.ix_(u, u)].ravel().tolist(),
        "flags_squares": ray + w[flags][cross].tolist(),
    }
    print("G", index, "kernel", width, "modulo", width - perimeters, flush=True)
    for name, rows in groups.items():
        print(index, name, *residual(rows), flush=True)


def square_projection(index, root, split=False):
    graph = Complex(build(index)[0])
    squares = np.array(graph.squares)
    triangles = np.array(graph.triangles)
    line = triangles[root]
    inside = graph.a[line].any(0)
    wings = graph.a[line].astype(bool)
    wings[:, line] = False
    fringe = wings.any(0)
    outside = ~inside
    d = len(graph.near[0]) - 2
    size = int(outside.sum())
    j = int(fringe[triangles].all(1).sum())
    q = int(fringe[squares].all(1).sum())
    outer = outside[squares].all(1)
    target = (size * (size - 7 * d + 27) + 6 * d * (d - 5)) // 4
    assert outer.sum() == target + 3 * j + q
    pairs = inside[squares].reshape(-1, 2, 2)
    active = (pairs.sum(2) <= 1).all(1) & ~outer
    chosen = squares[active]
    n = len(chosen)
    assert n == 3 * size * (d - 5) + 3 * d - 3 * j
    rays = [vector((chosen == v).any(1)) for v in range(graph.v)]
    flags = [
        [
            rays[a] & rays[p]
            for a in np.flatnonzero(wing)
            for p in graph.near[a]
            if outside[p]
        ]
        for wing in wings
    ]
    assert all(len(section) == 2 * size for section in flags)
    assert sum(r.bit_count() for section in flags for r in section) == 2 * n
    packed = np.packbits(graph.turning()[:, active], axis=1, bitorder="little")
    equations = {}
    for row in packed:
        insert(equations, int.from_bytes(row, "little"))
    del packed
    kernel = n - len(equations)
    cuts = {}
    residual = {}
    off = vector(~active)
    all_rays = [vector((squares == v).any(1)) for v in range(graph.v)]
    for a, b in graph.edges:
        if inside[a] or inside[b]:
            x = all_rays[a] & all_rays[b]
            insert(cuts, x)
            insert(residual, x & off)
    leak = len(cuts) - len(residual)
    assert kernel >= leak >= 0
    if split:
        split_data(index, graph, equations, active, wings, line, outside, leak)
        return

    def loss(blocks):
        extra = equations.copy()
        for block in blocks:
            for r in block:
                insert(extra, r)
        return n - len(extra)

    one = [loss([b]) for b in flags]
    two = [loss([flags[j - 1], flags[j - 2]]) for j in range(3)]
    three = loss(flags)
    single = loss([[1 << int(t) for t in np.flatnonzero(inside[chosen].sum(1) == 2)]])
    assert 0 <= single <= kernel
    print(
        index,
        root,
        j,
        q,
        int(outer.sum()),
        n,
        single,
        kernel,
        leak,
        *one,
        *two,
        three,
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--root", type=int, default=0, choices=range(243), metavar="N")
    parser.add_argument(
        "--sizes", type=int, nargs="+", default=[23, 24, 30, 40, 50, 60, 70]
    )
    parser.add_argument("--triangle", type=int)
    parser.add_argument("--split", action="store_true")
    args = parser.parse_args()
    if args.triangle is not None:
        if not args.split:
            print("G T j q outer active single kernel perimeters A B C BC AC AB ABC")
        for index in args.graphs:
            square_projection(index, args.triangle, args.split)
        return
    if not 0 < min(args.sizes) <= max(args.sizes) < 243:
        parser.error("Choose proper nonempty vertex sets")
    print("G size internal squares perimeters vertices other rank estimate")
    for index in args.graphs:
        evaluate(index, args.root, set(args.sizes))


if __name__ == "__main__":
    main()
