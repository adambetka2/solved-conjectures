import argparse
import ctypes
import math
import platform
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

PLAN = (
    np.asarray(
        [
            0,
            772500,
            1014000,
            1218500,
            1420500,
            1630000,
            1850500,
            2078000,
            2296000,
            2495000,
            2666000,
            2811500,
            2928500,
            3016000,
            3080000,
            3124000,
            3155000,
        ]
    )
    / 3155000
)
UNIT = 1_000_000


def load_kernel(path):
    source = Path(__file__).with_name("field_range.c")
    native = (
        "-mcpu=native"
        if platform.machine() in {"arm64", "aarch64"}
        else "-march=native"
    )
    mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run(
        [
            "clang",
            "-O3",
            native,
            "-ffast-math",
            "-Wall",
            "-Wextra",
            mode,
            "-fPIC",
            str(source),
            "-lm",
            "-o",
            str(path),
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(path))
    i, d, p = ctypes.c_int, ctypes.c_double, ctypes.c_void_p
    lib.range_slack.argtypes = [i, p, d, d, d, p, p, d, p]
    lib.range_slack.restype = d
    return lib.range_slack


def prices(beta, k=300):
    upper = 5 * beta / k * np.arange(1, k + 1)
    lower = 5 * beta / k * np.arange(k)
    caps = UNIT * beta / (1 + np.sqrt(9 + np.maximum(0, lower - beta) ** 2))
    t1 = np.arange(0, 5000)
    spatial = t1[:, None] * (upper**2 - (5 * beta) ** 2) + caps
    t1 = t1[spatial.max(axis=1).argmin()]
    l1 = (5 * t1 + 6) // 7
    t0 = math.ceil((caps + t1 * upper**2).max())
    l0 = math.ceil((UNIT - 2 * t0) / 4 - (5 * beta) ** 2 * (l1 - 0.5 * t1)) - 1
    return l0, l1, t0, t1


class Search:
    def __init__(self, kernel, beta, n, params):
        self.kernel = kernel
        self.n = n
        self.beta = beta
        self.coef = prices(beta)
        self.cuts = np.interp(
            np.linspace(0, 1, n + 1), np.linspace(0, 1, len(PLAN)), PLAN
        )
        self.params = np.array(params, dtype=np.float64)
        self.index = np.zeros(4, dtype=np.int32)
        self.rows = np.empty(math.comb(n + 3, 4), dtype=np.float64)
        self.inputs = (
            n,
            self.cuts.ctypes.data,
            beta,
            self.coef[0] / UNIT,
            self.coef[1] / UNIT,
            self.params.ctypes.data,
            self.index.ctypes.data,
        )

    def evaluate(self, all_rows=False):
        return self.kernel(
            *self.inputs, -math.inf, self.rows.ctypes.data if all_rows else None
        )

    def loss(self, z, scale):
        self.cuts[1:-1] = z
        slack = self.evaluate(True)
        if slack <= -9:
            return 10.0
        return -slack + np.log(np.exp((slack - self.rows) * scale).sum()) / scale

    def optimize(self, it):
        x = self.cuts[1:-1].copy()
        best = x.copy()
        value = self.evaluate()
        for scale in (50, 200, 1000, 4000, 30000):
            x = minimize(
                self.loss,
                x,
                args=(scale,),
                method="L-BFGS-B",
                options={"ftol": 1e-12, "maxiter": it, "maxls": 32},
            ).x
            self.cuts[1:-1] = x
            slack = self.evaluate()
            if slack > value:
                value = slack
                best = x.copy()
        self.cuts[1:-1] = best


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--beta", type=float, default=0.631)
    parser.add_argument("--intervals", type=int, default=16)
    parser.add_argument("--steps", type=int, default=0)
    parser.add_argument("--bench", type=int, default=0)
    parser.add_argument("--original", action="store_true")
    parser.add_argument("--no-overlap", action="store_true")
    parser.add_argument("--no-angle", action="store_true")
    parser.add_argument("--no-quartic", action="store_true")
    args = parser.parse_args()
    if not (
        0 < args.beta <= 1
        and 2 <= args.intervals <= 64
        and args.steps >= 0
        and args.bench >= 0
    ):
        parser.error(
            "Use 0 < beta <= 1, 2 to 64 intervals and nonnegative iteration counts"
        )
    overlap = int(not args.no_overlap and not args.original)
    angle = int(not args.no_angle and not args.original)
    quartic = angle and not args.no_quartic
    mode = 127 if quartic else (0 if args.original else 63)
    params = [
        0.75 if quartic else 1,
        0.7 if quartic else 1,
        overlap,
        21,
        0,
        mode,
        overlap,
        0,
        angle,
    ] + [0] * 3
    with tempfile.TemporaryDirectory() as tmp:
        kernel = load_kernel(Path(tmp) / "fields.so")
        search = Search(kernel, args.beta, args.intervals, params)
        if args.steps:
            t = time.perf_counter()
            search.optimize(args.steps)
            print(f"Search took {time.perf_counter() - t:.4f} s")
        slack = search.evaluate()
        cuts = np.rint(search.cuts * 5 * args.beta * UNIT).astype(np.int64)
        print(f"Approximate slack {slack:.8f} on {search.rows.size} assignments")
        if slack > -9:
            print("Worst indices", *search.index)
        print("Prices", *search.coef)
        print("Cuts", *cuts)
        if args.bench:
            t = time.perf_counter()
            for _ in range(args.bench):
                search.evaluate()
            print(
                f"Mean {(time.perf_counter() - t) / args.bench * 1e6:.2f} µs per pass"
            )
        print("Exploratory only. Lean must verify the proposed intervals and prices.")


if __name__ == "__main__":
    main()
