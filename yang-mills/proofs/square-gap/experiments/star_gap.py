import argparse
import ctypes as ct
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.linalg import eigh


def build(path):
    source = Path(__file__).resolve().with_suffix(".cpp")
    native = (
        "-mcpu=native"
        if platform.machine() in {"arm64", "aarch64"}
        else "-march=native"
    )
    mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run(
        [
            "clang++",
            "-std=c++17",
            "-O3",
            native,
            "-ffast-math",
            mode,
            "-Wall",
            "-Wextra",
            "-fPIC",
            "-I",
            str(source.parents[3] / "ymcore" / "include"),
            str(source),
            "-o",
            str(path),
        ],
        check=True,
    )
    sample = ct.CDLL(str(path)).sample_star
    sample.argtypes = (ct.c_void_p, ct.c_int, ct.c_int, ct.c_uint64, ct.c_void_p)
    sample.restype = None
    return sample


ix, jx = np.tril_indices(8, -1)


def field(name, beta, seed):
    a = np.zeros((8, 8, 4))
    rng = np.random.default_rng(seed)
    for i, j in zip(ix, jx):
        if i // 2 == j // 2:
            continue
        q = np.array([1.0, 0, 0, 0])
        if name == "random":
            q = rng.normal(size=4)
            q /= np.linalg.norm(q)
        if name == "center":
            q *= rng.choice([-1, 1])
        if name == "negative":
            q *= -1
        if name == "halves" and i // 4 != j // 4:
            q *= 0
        if name == "split" and i // 4 != j // 4:
            q *= 1 - 2 * (i % 2)
        if name == "planes" and i // 2 % 2 != j // 2 % 2:
            q *= 1 - 2 * ((i // 2 + j // 2) // 4)
        a[i, j] = beta * q
        a[j, i] = beta * q * [1, -1, -1, -1]
    return a


def trial(sample, name, beta, n, seed):
    a = field(name, beta, seed)
    gram = np.zeros((224, 224))
    total = np.zeros(224)
    for k in range(0, n, 8192):
        data = np.empty((min(n - k, 8192), 224))
        sample(a.ctypes.data, 100, len(data), seed + k, data.ctypes.data)
        total += data.sum(axis=0)
        gram += data.T @ data
    gram = (gram - np.outer(total, total) / n) / n
    var = gram[:112, :112]
    energy = (gram[112:, :112] + gram[:112, 112:]) / 2
    square = gram[112:, 112:]
    v = a[ix, jx].copy()
    v[:, 1:] *= -1
    v = v.ravel()
    if not np.any(v):
        v[:] = 1.0
    return np.array(
        [
            eigh(energy, var, eigvals_only=True, subset_by_index=[0, 0])[0],
            eigh(square, energy, eigvals_only=True, subset_by_index=[0, 0])[0],
            v @ energy @ v / (v @ var @ v),
            v @ square @ v / (v @ energy @ v),
        ]
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--beta", type=float, nargs="+", default=[0, 0.6, 0.8, 1.5, 2.2]
    )
    parser.add_argument(
        "--twist",
        choices=["flat", "random", "center", "negative", "halves", "split", "planes"],
        nargs="+",
        default=["flat", "random", "center"],
    )
    parser.add_argument("--sweeps", type=int, default=60000)
    parser.add_argument("--seed", type=int, default=5)
    args = parser.parse_args()
    if min(args.beta) < 0 or max(args.beta) > 2.2 or args.sweeps < 2000:
        parser.error("Use beta in [0,2.2] and at least 2000 sweeps")
    with tempfile.TemporaryDirectory() as tmp:
        sample = build(Path(tmp) / "star.so")
        print(
            "Sampled quotients on the pair observables and on the fixed action. No certified bound."
        )
        print("beta twist pair_H pair_H2 action_H action_H2")
        for beta in args.beta:
            for name in args.twist:
                print(
                    beta,
                    name,
                    *np.round(trial(sample, name, beta, args.sweeps, args.seed), 6),
                )


if __name__ == "__main__":
    main()
