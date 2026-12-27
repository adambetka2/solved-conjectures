import argparse
import os
import pathlib
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.interpolate import PchipInterpolator

HERE = pathlib.Path(__file__).resolve().parent


def log_det(side, time):
    k = 4 * np.sin(np.pi * np.arange(side) / side) ** 2
    s = (k[:, None, None] + k[None, :, None] + k[None, None, :]).ravel()
    rows = (s + w for w in 4 * np.sin(np.pi * np.arange(time) / time) ** 2)
    return sum(np.log(v[v > 1e-12]).sum() for v in rows)


def weak_defect(t):
    return -3 * (2 * log_det(3 * t, t) - log_det(3 * t, 2 * t))


def measure(program, side, time, beta, sweeps):
    out = subprocess.run([program, str(side), str(time), str(beta), str(sweeps // 15), str(sweeps), "1"],
                         capture_output=True, text=True, check=True).stdout.split()
    return float(out[3]), float(out[4])


def defect(pool, program, t, betas, sweeps):
    short = [pool.submit(measure, program, 3 * t, t, b, sweeps) for b in betas]
    long = [pool.submit(measure, program, 3 * t, 2 * t, b, sweeps) for b in betas]
    slope = np.array([2 * s.result()[0] - l.result()[0] for s, l in zip(short, long)])
    error = np.array([np.hypot(2 * s.result()[1], l.result()[1]) for s, l in zip(short, long)])
    value = np.concatenate([[0], np.cumsum((slope[1:] + slope[:-1]) / 2 * np.diff(betas))])
    return value, np.sqrt(np.cumsum((error * np.gradient(betas)) ** 2))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sweeps", type=int, default=3000)
    ap.add_argument("--time", type=int, default=2)
    ap.add_argument("--start", type=float, default=1.8)
    ap.add_argument("--jobs", type=int, default=max(1, os.cpu_count() - 1))
    a = ap.parse_args()
    print("large beta: change of the defect when t doubles, minus its value for 16 to 32")
    sizes = [(2, 4), (3, 6), (4, 8), (6, 12), (8, 16), (12, 24)]
    base = weak_defect(32) - weak_defect(16)
    print("  " + "  ".join(f"{s} to {d}: {weak_defect(d) - weak_defect(s) - base:.2f}" for s, d in sizes), flush=True)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(a.jobs) as pool:
        program = str(pathlib.Path(folder) / "thermal_defect")
        subprocess.run(["clang", "-O3", "-ffast-math", "-o", program, str(HERE / "thermal_defect.c"), "-lm"], check=True)
        small = np.concatenate([[0.1, 0.4, 0.7, 1.0, 1.3], np.arange(1.5, 3.05, 0.1)])
        large = np.arange(a.start, 3.05, 0.1)
        two, two_error = defect(pool, program, a.time, small, 4 * a.sweeps)
        four, four_error = defect(pool, program, 2 * a.time, large, a.sweeps)
    grid = np.linspace(small[0], small[-1], 4000)
    curve = PchipInterpolator(small, two)(grid)
    print(f"simulation: beta, defect for t = {2 * a.time}, defect for t = {a.time}, largest shift delta that the inequality allows")
    for b, d, e in zip(large, four, four_error):
        k = np.argmax(curve >= d)
        print(f"  {b:.1f}  {d:7.2f} +- {e:.2f}  {np.interp(b, grid, curve):7.2f} +- {two_error[-1]:.2f}  {b - grid[k]:.2f}")


if __name__ == "__main__":
    main()
