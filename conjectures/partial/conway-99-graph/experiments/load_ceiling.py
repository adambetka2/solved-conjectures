import numpy as np
from scipy.optimize import linprog, minimize

EDGES = 693
TYPES = np.array([(p, w) for p in range(7) for w in range(13)])
LOAD = 2 * TYPES[:, 0] + TYPES[:, 1]


def base(b, g, d):
    fourth = 12 - 2 * b
    return fourth, 12 * ((b * b + 2 * g) * 12 + g * g + 48 * d * d) - 24 * b * g + 144 * fourth


def uniform(x, wedges, prisms):
    b, g, d, u = x
    if d < 0 or u < 0 or b > 0:
        return 1e3
    bent, returns = 2 * wedges / EDGES, 2 * prisms / EDGES
    fourth, total = base(b, g, d)
    total += fourth * (384 + 7 * returns + 5 * bent)
    total += returns * (24 * b - 35 - b * b - 2 * g + 46 * d * d) + bent * (48 * d - 4 * b * d - d * d)
    total += 2 * u * (288 - 24 * b + (24 * b - 2 * g) * returns + 24 * d * bent)
    total += u * u * (288 + 24 * returns)
    value = 121 - 11 * b + g + 22 * d + u * 49 / 3
    return EDGES * total / (23 * value * value) if value > 20 else 1e3


def weighted(x, wedges, prisms):
    b, g, d, c = x
    if d < 0 or b > 0 or not 0 <= c <= 0.5:
        return 1e3
    fourth, total = base(b, g, d)
    row = np.maximum(1 + c * (2 - LOAD), 0)
    own = 24 * b - 35 - b * b - 2 * g + 3 * fourth
    cost = row * (total + 408 * fourth + 2 * own * TYPES[:, 0])
    worst = linprog(-cost, A_eq=[np.ones(len(TYPES)), TYPES[:, 0], TYPES[:, 1]],
                    b_eq=[1, prisms / EDGES, wedges / EDGES], method="highs")
    if not worst.success:
        return 1e3
    shared = (46 * d * d + 4 * fourth) * prisms + (48 * d - 4 * b * d - d * d + 2 * fourth) * wedges
    value = 121 - 11 * b + g + 22 * d
    return (-EDGES * worst.fun + 2 * (1 + 2 * c) * shared) / (23 * value * value) if value > 20 else 1e3


def best(test, start, *args):
    x = np.array(start)
    for _ in range(3):
        r = minimize(test, x, args=args, method="Nelder-Mead",
                     options=dict(maxiter=3000, maxfev=3000, xatol=1e-7, fatol=1e-7))
        x = r.x
    return r.fun


if __name__ == "__main__":
    for wedges in (0, 800, 1500, 1800, 2100, 2772):
        for prisms in (0, 300, 600, 1200):
            if 6 * wedges + 4 * prisms > 24 * EDGES:
                continue
            u = best(uniform, (-0.5, -8.1, 1.7, 1.0), wedges, prisms)
            v = best(weighted, (-0.5, -8.1, 1.7, 0.05), wedges, prisms)
            print(f"wedge sum {wedges}, prism sum {prisms}: uniform {u:.2f}, weighted {v:.2f}, "
                  f"smaller {min(u, v):.2f}", flush=True)
