import argparse

import numpy as np

import sister_graphs as sg


class Side:
    def __init__(self, n, sign):
        g = sg.Graph(n)
        self.g, self.v, self.c, self.sign = g, g.v, g.d-2, sign
        self.N, self.A = len(g.S), g.A.astype(float)
        self.s, self.ed = np.array(g.S), np.array(g.E)
        self.reps, self.h = np.array(g.reps), len(g.H)
        w, V = np.linalg.eigh(self.A)
        lam = np.round(w).astype(int)
        self.modes = [V[:, lam == l]@V[:, lam == l].T for l in sorted(set(lam))[::-1]]
        self.stars, self.triangles = np.zeros((g.v, len(g.E))), np.zeros((len(g.tri), len(g.E)))
        for (x, y), t in g.ei.items():
            self.stars[x, t] = self.stars[y, t] = 1
        for t, (x, y, z) in enumerate(g.tri):
            self.triangles[t, [g.edge(x, y), g.edge(y, z), g.edge(x, z)]] = 1

    def lift(self, c):
        s, M = self.s, np.zeros((c.shape[1], self.v, self.v))
        for a, b, e in ((0, 1, 1), (2, 3, self.sign)):
            M[:, s[:, a], s[:, b]] = M[:, s[:, b], s[:, a]] = e*c.T/2
        return M

    def push(self, M):
        s = self.s
        return sum(e*(M[:, s[:, a], s[:, b]]+M[:, s[:, b], s[:, a]])
                   for a, b, e in ((0, 1, 1), (2, 3, self.sign))).T/2

    def from_rows(self, b):
        M = b.T[:, :, None]*np.ones((1, 1, self.v))
        return self.push((M+M.transpose(0, 2, 1))/2)

    def weights(self, B):
        e, M = self.ed, np.zeros((B.shape[1], self.v, self.v))
        M[:, e[:, 0], e[:, 1]] = M[:, e[:, 1], e[:, 0]] = B.T/np.sqrt(2)
        return M

    def values(self, M):
        return M[:, self.ed[:, 0], self.ed[:, 1]].T*np.sqrt(2)

    def operators(self):
        unit = np.zeros((self.N, len(self.reps)))
        unit[self.reps, np.arange(len(self.reps))] = 1
        X = self.lift(unit)
        AX = self.A@X
        ad, sand, row = AX+AX.transpose(0, 2, 1), AX@self.A, X.sum(1).T
        rows = [self.from_rows(Q@row) for Q in self.modes]
        if self.sign < 0:
            ops = [self.push(sand)+self.c*unit, self.push(ad+X)]+rows[1:]
        else:
            ops = [self.push(self.c*X-ad/2-sand)]+rows
        T = np.array([self.h*o[self.reps, np.arange(len(self.reps))].sum() for o in ops])
        return T, np.array([[self.h*(a*b).sum() for b in ops] for a in ops])

    def source(self):
        if self.sign < 0:
            q, r = np.vstack([self.stars, self.triangles]), 1
        else:
            q, r = self.stars@self.triangles.T, 3**.5
        _, s, vt = np.linalg.svd(q)
        B = vt[(s > 1e-8).sum():].T
        B = B if self.sign < 0 else self.triangles.T@B/r
        out, b = np.zeros((len(self.ed), B.shape[1])), 0.
        for i in range(0, B.shape[1], 60):
            M = self.weights(B[:, i:i+60])
            AM = self.A@M
            if self.sign < 0:
                W = AM@self.A
                out[:, i:i+60], image = self.values(W), self.push(W)
            else:
                Y = self.lift(self.push(AM+AM.transpose(0, 2, 1)))
                AY = self.A@Y
                W = AY@self.A+(AY+AY.transpose(0, 2, 1))/2
                out[:, i:i+60], image = self.values(W), self.push(self.c*Y-W)
            b += (image**2).sum()
        K = self.c*np.eye(B.shape[1])+B.T@out if self.sign < 0 else 3*B.T@out
        return B.shape[1], np.trace(K), b, (K**2).sum()

    def bounds(self):
        T, G = self.operators()
        size, a, b, c = self.source()
        v, e, t = self.v, len(self.ed), len(self.g.tri)
        ranks = [round(np.trace(Q)) for Q in self.modes]
        squares = self.N+ranks[1]*ranks[2]+e+v+1-v*(v+1)//2
        shift = 0 if self.sign < 0 else e-v-t+1-squares
        best = []
        for t in np.linspace(0, .2, 401):
            U, H = T.copy(), G.copy()
            U[0] += t*a
            H[0, 0] += 2*t*b+t*t*c
            best.append(self.N-U@np.linalg.solve(H, U)-shift)
        return size, best[0], min(best)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("graph", type=int, choices=range(1, 9))
    n = p.parse_args().graph
    for name, sign in (("square", -1), ("dual", 1)):
        size, rows, best = Side(n, sign).bounds()
        print(f"G{n} {name} side: {size} source weights, rows {rows:.1f}, with source {best:.1f}")
