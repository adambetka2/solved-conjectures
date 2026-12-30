import argparse

import numpy as np
from scipy import sparse

from boundary_turns import insert, solutions
from sister_graphs import build
from square_surfaces import Complex


def bits(rows, width):
    m = (width + 7) // 8
    raw = b"".join(int(r).to_bytes(m, "little") for r in rows)
    b = np.frombuffer(raw, np.uint8).reshape((len(rows), m))
    return np.unpackbits(b, axis=1, bitorder="little")[:, :width].astype(np.int32)


def pack(array):
    data = np.packbits(array & 1, bitorder="little", axis=1)
    return [int.from_bytes(r, "little") for r in data]


def combine(rows, values):
    result = []
    for r in rows:
        v = 0
        while r:
            j = r.bit_length() - 1
            v ^= values[j]
            r ^= 1 << j
        result.append(v)
    return result


class Exterior:
    def __init__(self, number, line):
        graph = Complex(build(number)[0])
        self.n = graph.v
        self.a = sparse.csr_matrix(graph.a, dtype=np.int32)
        self.s = np.array(graph.squares)
        self.x, self.y, self.p, self.q = self.s.T
        self.center = np.array(graph.triangles[line])
        self.inside = graph.a[self.center].any(0)
        pairs = self.inside[self.s].reshape(-1, 2, 2).sum(2)
        self.outer = (pairs == 0).all(1)
        self.active = (pairs <= 1).all(1) & ~self.outer
        self.middle = ~(self.active | self.outer)
        self.central = np.isin(self.s, self.center).reshape(-1, 2, 2).sum(2)
        self.inner = pairs[:, 0] > pairs[:, 1]
        assert not self.central[self.outer | self.active].any()
        self.d = int(self.active.sum())
        indices = [0] * len(self.s)
        for t, i in enumerate(np.flatnonzero(self.active)):
            indices[i] = 1 << t

        def row(x, y):
            answer = 0
            for i, j in ((x, y), (y, x)):
                for k in graph.near[j]:
                    r = graph.square[i, k]
                    if r >= 0:
                        answer ^= indices[r]
            return answer

        self.dx = [row(x, y) for x, y in self.s[:, :2]]
        self.dp = [row(p, q) for p, q in self.s[:, 2:]]
        self.rows = [a ^ b for a, b in zip(self.dx, self.dp)]
        self.rows.extend(self.dx[i] for i in np.flatnonzero(self.outer))
        table = {}
        for v in self.rows:
            insert(table, v)
        self.free, cols = solutions(table, self.d)
        self.z = len(self.free)
        active = bits(cols, self.z)
        self.mixed = bits(combine(self.dx, cols), self.z)
        self.fixed = self.mixed.copy()
        self.fixed[self.active] ^= active
        assert not self.mixed[self.outer].any()
        assert not self.fixed[self.outer].any()

    def sign(self, mode):
        if mode == "first":
            plus = np.zeros(len(self.s), bool)
        elif mode == "inner":
            plus = ~self.inner
        elif mode == "outer":
            plus = self.inner
        elif mode == "center":
            plus = self.central[:, 0] < self.central[:, 1]
        else:
            raise ValueError(mode)
        return np.where(plus[:, None], 1, -1)

    def products(self, m, c):
        def form(y, sign):
            t = np.zeros((self.n, self.n, self.z), np.int32)
            t[self.x, self.y] = t[self.y, self.x] = y
            t[self.p, self.q] = t[self.q, self.p] = sign * y
            return t

        def mul(x):
            return (self.a @ x.reshape(self.n, -1)).reshape(x.shape)

        def flip(x):
            return x.swapaxes(0, 1)

        a = form(m, -1)
        b = form(c, 1)
        t = mul(a)
        v = mul(b)
        return t + flip(t) + a, v - flip(v)

    def syndrome(self, m, c, base):
        p, q = self.products(m, c)
        assert not (p % base).any() and not (q % base).any()
        w = ((p // base) ^ (q // base)) & 1
        g = (self.a @ w.reshape(self.n, -1)).reshape(w.shape)
        obstruction = (g ^ g.swapaxes(0, 1) ^ (q // base)) & 1
        x = w[self.x, self.y]
        y = w[self.p, self.q]
        return x, np.vstack((x ^ y, x[self.outer])), obstruction

    def lift(self, mode, depth):
        sign = self.sign(mode)
        m = self.mixed.copy()
        c = self.fixed.copy()
        c[self.middle] *= sign[self.middle]
        profile = [self.z]
        for k in range(1, depth):
            base = 1 << k
            c[self.middle] = sign[self.middle] * m[self.middle]
            x, rhs, extra = self.syndrome(m, c, base)
            system = {}
            for row, b in zip(self.rows, pack(rhs)):
                insert(system, (row << self.z) ^ b)
            for row in pack(extra.reshape(-1, self.z)):
                insert(system, row)
            pivots = {j: v for j, v in system.items() if j <= self.z}
            free, coeff = solutions(pivots, self.z)
            if not free:
                profile.extend([0] * (depth - k))
                break
            u = [0] * self.d
            mask = (1 << self.z) - 1
            for j in range(self.d):
                if j + 1 + self.z not in system:
                    continue
                v = system[j + 1 + self.z] ^ (1 << (j + self.z))
                t = combine([v & mask], coeff)[0]
                r = v >> self.z
                while r:
                    l = r.bit_length() - 1
                    t ^= u[l]
                    r ^= 1 << l
                u[j] = t
            h = bits(coeff, len(free))
            am = ((x @ h) ^ bits(combine(self.dx, u), len(free))) & 1
            ac = am.copy()
            ac[self.active] ^= bits(u, len(free))
            assert not am[self.outer].any()
            tm = m @ h + base * am
            tc = c @ h + base * ac
            piv = sorted(j - 1 for j in pivots)
            m = np.column_stack((tm, 2 * m[:, piv])) % (2 * base)
            c = np.column_stack((tc, 2 * c[:, piv])) % (2 * base)
            assert not (m[self.outer] | c[self.outer]).any()
            assert not (
                (c[self.middle] - sign[self.middle] * m[self.middle]) % (2 * base)
            ).any()
            a, b = self.products(m, c)
            assert not (a % (2 * base)).any() and not (b % (2 * base)).any()
            basis = {}
            for y in pack(m[self.active] ^ c[self.active]):
                insert(basis, y)
            profile.append(len(basis))
            if not basis:
                profile.extend([0] * (depth - 1 - k))
                break
        return profile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("graphs", type=int, nargs="+", choices=range(1, 9))
    parser.add_argument("--triangle", type=int, default=0)
    parser.add_argument("--depth", type=int, default=2, choices=range(1, 10))
    parser.add_argument(
        "--modes",
        nargs="+",
        choices=["first", "inner", "outer", "center"],
        default=["first", "inner", "outer"],
    )
    args = parser.parse_args()
    for i in args.graphs:
        e = Exterior(i, args.triangle)
        print(i, "binary", e.z, flush=True)
        for mode in args.modes:
            print(i, mode, *e.lift(mode, args.depth), flush=True)


if __name__ == "__main__":
    main()
