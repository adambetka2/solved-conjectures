import argparse
import time

import numpy as np

SIGN = np.array([1.0, -1.0, -1.0, -1.0])


def mul(a, b):
    v = a[..., :1] * b[..., 1:] + b[..., :1] * a[..., 1:] + np.cross(a[..., 1:], b[..., 1:])
    return np.concatenate([a[..., :1] * b[..., :1] - (a[..., 1:] * b[..., 1:]).sum(-1, keepdims=True), v], -1)


def inv(a):
    return a * SIGN


def haar(rng, shape):
    v = rng.normal(size=shape + (4,))
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def draw(rng, field):
    k = np.linalg.norm(field, axis=-1)
    axis = np.where(k[:, None] > 1e-12, field / np.maximum(k, 1e-12)[:, None], np.eye(4)[0])
    b = 3 / (2 * k + np.sqrt(4 * k * k + 9))
    x0 = (1 - b) / (1 + b)
    c = k * x0 + 3 * np.log(1 - x0 * x0)
    w, left = np.zeros(len(k)), np.arange(len(k))
    while len(left):
        z, u = rng.beta(1.5, 1.5, len(left)), rng.random(len(left))
        bb = b[left]
        t = (1 - (1 + bb) * z) / (1 - (1 - bb) * z)
        ok = k[left] * t + 3 * np.log(1 - x0[left] * t) - c[left] >= np.log(u)
        w[left[ok]] = t[ok]
        left = left[~ok]
    r = rng.normal(size=field.shape)
    r -= (r * axis).sum(-1, keepdims=True) * axis
    r /= np.linalg.norm(r, axis=-1, keepdims=True)
    return w[:, None] * axis + np.sqrt(np.maximum(1 - w * w, 0))[:, None] * r


class Slice:
    def __init__(self, side, beta, pin, flux, seed):
        self.side, self.beta, self.rng = side, beta, np.random.default_rng(seed)
        self.x = np.stack(np.meshgrid(*[np.arange(side)] * 3, indexing="ij"), -1)
        self.even = self.x.sum(-1) % 2 == 0
        self.sign = np.ones((3,) + (side,) * 3)
        if flux:
            self.sign[1] = (-1.0) ** self.x[..., 0]
            self.sign[2] = (-1.0) ** (self.x[..., 0] + self.x[..., 1])
        self.pin = pin * beta * self.sign
        self.U = haar(self.rng, (3,) + (side,) * 3)

    def staples(self, m):
        U, total = self.U, 0
        for n in range(3):
            if n != m:
                a, b, c = np.roll(U[n], -1, m), np.roll(U[m], -1, n), U[n]
                total = total + mul(mul(c, b), inv(a))
                total = total + np.roll(mul(mul(inv(c), U[m]), a), 1, n)
        return total

    def sweep(self):
        for m in range(3):
            for half in (self.even, ~self.even):
                field = self.beta * self.staples(m)
                field[..., 0] += self.pin[m]
                self.U[m][half] = draw(self.rng, field[half])

    def tilt(self):
        return self.sign[..., None] * self.U[..., 1:]

    def flux(self):
        out = []
        for m in range(3):
            for n in range(m + 1, 3):
                p = mul(mul(self.U[m], np.roll(self.U[n], -1, m)), inv(mul(self.U[n], np.roll(self.U[m], -1, n))))
                out.append(p[..., 0].mean())
        return np.mean(out)


def structure(s, warm, keep):
    for _ in range(warm):
        s.sweep()
    total, action = 0, 0
    for _ in range(keep):
        s.sweep()
        f = np.fft.fftn(s.tilt(), axes=(1, 2, 3))
        total = total + np.einsum("mxyzc,nxyzc->xyzmn", f, f.conj()) / s.side ** 3
        action += s.flux()
    values = np.linalg.eigvalsh(total / keep)[..., -1]
    k = np.unravel_index(values.argmax(), values.shape)
    top = values[k]
    near = [values[tuple((np.array(k) + d) % s.side)] for d in np.vstack([np.eye(3, dtype=int), -np.eye(3, dtype=int)])]
    ratio = top / np.mean(near) - 1
    length = np.sqrt(max(ratio, 0)) / (2 * np.sin(np.pi / s.side))
    return top, k, length, action / keep


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=float, nargs="+", default=[1.0, 2.0, 3.0, 4.0, 6.0])
    ap.add_argument("--pin", type=float, nargs="+", default=[2.0])
    ap.add_argument("--side", type=int, nargs="+", default=[4, 8, 12])
    ap.add_argument("--flat", action="store_true")
    ap.add_argument("--warm", type=int, default=300)
    ap.add_argument("--keep", type=int, default=600)
    args = ap.parse_args()
    t0 = time.time()
    for pin in args.pin:
        for beta in args.beta:
            for side in args.side:
                top, k, length, action = structure(Slice(side, beta, pin, not args.flat, side), args.warm, args.keep)
                print(f"pin {pin:.2f} beta {beta:.2f} side {side:2d} largest mode {top:9.3f} per site {top / side ** 3:.4f} "
                      f"at {tuple(int(q) for q in k)} length/side {length / side:.3f} plaquette {action:+.3f} [{time.time() - t0:.0f}s]", flush=True)
