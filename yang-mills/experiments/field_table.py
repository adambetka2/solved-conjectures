import argparse
import itertools
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

N = 10**6
LINKS = range(4)
FILE = Path(__file__).parents[1] / "proofs/square-gap/lean/SquareGap/ClassTable.lean"
CUTS = [0, 0.167, 0.338, 0.499, 0.629, 0.735, 0.818, 0.881, 0.932, 0.971, 1]
CHAIN = {0: (1, 2, 3), 1: (0, 2, 3), 2: (0, 1, 3), 3: (0, 1, 2)}
ORDER = {(0, 1): (2, 3), (0, 2): (1, 3), (0, 3): (1, 2), (1, 0): (2, 3), (1, 2): (0, 3), (1, 3): (0, 2),
         (2, 0): (1, 3), (2, 1): (0, 3), (2, 3): (1, 0), (3, 0): (2, 1), (3, 1): (2, 0), (3, 2): (1, 0)}


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -((-x.numerator) // x.denominator)


def frac(n):
    return Q(n, N)


def pos(x):
    return max(x, Q(0))


def root_down(x):
    return isqrt(floor(x * N * N))


def root_up(x):
    n = isqrt(ceil(x * N * N))
    while frac(n) ** 2 < x:
        n += 1
    return n


def cap_up(k2, power):
    n = int(N / (1 + float(9 + k2) ** 0.5) ** (1 / power)) - 2
    while (1 / frac(n) ** power - 1) ** 2 > 9 + k2:
        n += 1
    return n


def arc(n):
    return 1 / (2 * (frac(n) + 3) * (1 + frac(n)) ** 2)


def sag(a, b):
    return Q(2, 3) * arc(a) + Q(1, 3) * arc(b)


def split(top, err):
    n = err + err * err
    return ceil(top / (1 - n) * N), ceil((n + n * n) / (1 - n) * N)


class Table:
    def __init__(self, beta, cuts, l0, l1):
        self.beta, self.l0, self.l1 = beta, l0, l1
        self.cut = [round(5 * beta * x) for x in cuts]
        self.m = len(cuts) - 1
        b = frac(beta)
        lo = [frac(c) for c in self.cut[:-1]]
        hi = [frac(c) for c in self.cut[1:]]
        allowed = [frac(l0) + frac(l1) * x * x for x in lo]
        self.g = ceil((1 - allowed[-1]) * N)
        self.w = [min(N, floor((2 - (1 - x) / frac(self.g)) * N)) for x in allowed]
        self.u = [cap_up(h * h + b * b, 1) for h in hi]
        self.c = [cap_up(h * h, 1) for h in hi]
        t = [b * h * frac(u) for h, u in zip(hi, self.u)]
        mb = [h * frac(c) for h, c in zip(hi, self.c)]
        self.T = ceil(max(t) * N)
        self.U = ceil(max(t) * max(mb) * N)
        self.s2, self.s3, self.s4 = ([cap_up(pos(x - frac(d)) ** 2, 2) for x in lo] for d in (beta, self.T, self.U))
        self.o = [root_down(9 + x * x) for x in lo]
        self.x = [root_down(9 + pos(x - b) ** 2) for x in lo]
        self.z = [root_down(9 + pos(x - frac(self.T)) ** 2) for x in lo]
        self.y = [root_up(4 + (h + frac(self.T)) ** 2) for h in hi]
        e = [sag(o, x) * (b * h) ** 2 for o, x, h in zip(self.o, self.x, hi)]
        far = [sag(o, z) * h * h for o, z, h in zip(self.o, self.z, hi)]
        near = [1 - 3 / (2 + frac(y)) for y in self.y]
        self.p, self.q = zip(*(split(a, r) for a, r in zip(t, e)))
        both = [[split(t[k] * mb[l], e[k] * near[l] + t[k] ** 2 * far[l]) for l in range(self.m)] for k in range(self.m)]
        self.pp = [[a for a, _ in row] for row in both]
        self.qq = [[a for _, a in row] for row in both]

    def slack(self, c):
        a = [[self.beta * self.s2[c[i]] * self.s2[c[j]] // N**2 + 1 for j in LINKS] for i in LINKS]
        b = [[[self.p[c[j]] * self.s3[c[i]] * self.s3[c[k]] // N**2 + self.q[c[j]] + 1 for j in LINKS] for k in LINKS]
             for i in LINKS]
        d = [[0] * 4 for _ in LINKS]
        for i, j in ORDER:
            d[i][j] = min(self.pp[c[k]][c[l]] * self.s4[c[i]] * self.s4[c[j]] // N**2 + self.qq[c[k]][c[l]] + 1
                          for k, l in (ORDER[i, j], ORDER[i, j][::-1]))
        w = [self.w[x] for x in c]
        g = self.g
        top_a = max(a[i][j] for i, j in ORDER)
        top_b = max(b[i][k][j] for i, k, j in itertools.permutations(LINKS, 3))
        r = sum(w) * N + 2 * top_a * top_b - (g + 2 * N + 2 * top_a + 2 * top_b) * N
        if r <= 0:
            return -1
        rest = {i: [j for j in LINKS if j != i] for i in LINKS}
        heavy = [w[i] ** 2 * N + sum(w[i] * w[j] * a[i][j] for j in rest[i]) for i in LINKS]
        light = {(i, j): w[i] * w[j] * (N - a[i][j]) for i, j in ORDER}
        gain = {(i, m): (0 if m == CHAIN[i][2] else 20 * heavy[i])
                + 21 * sum(light[i, j] for j in rest[i] if ORDER[i, j][0] == m) for i, m in ORDER}
        tilt = {(i, j): d[i][j] if gain[i, j] * d[i][j] <= 10 * N * g * r else 0 for i, j in ORDER}

        def chain(i):
            j, k, l = CHAIN[i]
            loops = d[j][k] * d[i][j] * d[i][k] + d[j][l] * d[i][j] * d[i][l] + d[k][l] * d[i][k] * d[i][l]
            return 20 * N * ((r * w[i] + heavy[i]) * (a[i][j] ** 2 + b[i][k][j] ** 2) * N + r * w[i] * d[i][l] ** 2 * N
                             + 2 * heavy[i] * loops)

        def pair(i, j):
            k, l = ORDER[i, j]
            return light[i, j] * (21 * N * (b[i][k][j] ** 2 * N + 2 * d[k][l] * d[i][k] * d[i][l])
                                  + 420 * (b[j][k][i] ** 2 + d[j][l] ** 2) * d[i][j] ** 2)

        pull = {(i, j): (20 * N * g * r - gain[i, j] * tilt[i, j] - gain[j, i] * tilt[j, i]) * d[i][j] for i, j in ORDER}
        load = [20 * N**4 * r * g + chain(i) + sum(pair(i, j) for j in rest[i])
                + N**2 * sum(gain[j, i] * tilt[j, i] ** 2 for j in rest[i]) for i in LINKS]
        top = [20 * N**4 * r * w[i] for i in LINKS]
        if any(t <= k for t, k in zip(top, load)):
            return -1
        v = [N] * 4
        for _ in range(3):
            v = [v[i] // 2 + N**2 * sum(pull[i, j] * v[j] for j in rest[i]) // (top[i] - load[i]) + 1 for i in LINKS]
        return min(1 - N**2 * sum(pull[i, j] * v[j] for j in rest[i]) / ((top[i] - load[i]) * v[i]) for i in LINKS)

    def worst(self):
        return min((self.slack(c), c) for c in itertools.combinations_with_replacement(range(self.m), 4))

    def lean(self):
        def row(xs):
            return "![" + ", ".join(map(str, xs)) + "]"

        def grid(rows):
            return "![" + ",\n    ".join(map(row, rows)) + "]"

        fields = [("β", self.beta), ("g", self.g), ("T", self.T), ("U", self.U), ("l₀", self.l0), ("l₁", self.l1),
                  ("cut", row(self.cut)), ("w", row(self.w)), ("s₂", row(self.s2)), ("s₃", row(self.s3)),
                  ("s₄", row(self.s4)), ("u", row(self.u)), ("c", row(self.c)), ("o", row(self.o)), ("x", row(self.x)),
                  ("y", row(self.y)), ("z", row(self.z)), ("p", row(self.p)), ("q", row(self.q)), ("pp", grid(self.pp)),
                  ("qq", grid(self.qq))]
        body = "\n".join(f"  {k} := {v}" for k, v in fields)
        return f"""module

public import SquareGap.FieldTable

@[expose] public section
set_option autoImplicit false

namespace Results.YMSquareBound

def classes : Table {self.m} where
{body}

theorem classes_sound : classes.Sound := by decide +kernel

theorem classes_good : ∀ c₀ c₁ c₂ c₃, c₀ ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ c₃ → classes.check ![c₀, c₁, c₂, c₃] = true := by
  decide +kernel

end Results.YMSquareBound
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=int, default=600000)
    ap.add_argument("--l0", type=int, default=167672)
    ap.add_argument("--l1", type=int, default=2254)
    ap.add_argument("--cuts", type=float, nargs="+", default=CUTS)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    table = Table(args.beta, args.cuts, args.l0, args.l1)
    slack, worst = table.worst()
    print(f"smallest relative slack {slack:.4f} at classes {worst}")
    if args.write:
        FILE.write_text(table.lean())
    else:
        print("table unchanged" if FILE.read_text() == table.lean() else "table differs from the Lean file")


if __name__ == "__main__":
    main()
