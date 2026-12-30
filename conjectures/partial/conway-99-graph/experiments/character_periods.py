import itertools
import sys

import numpy as np

from sister_graphs import PRIME as q, Graph, characters, rank_mod


def certify(n):
    w = next(pow(a, (q-1)//3, q) for a in range(2, 50) if pow(a, (q-1)//3, q) != 1)
    power = [1, w, w*w % q]
    g = Graph(n)
    seen, reps = set(), []
    for p in itertools.combinations(range(g.v), 2):
        if p not in seen:
            reps.append(p)
            seen.update(g.move(h, p) for h in g.H)
    orbit, shift, count = -np.ones(len(g.E), int), np.zeros(len(g.E), int), 0
    for i, (a, b) in enumerate(g.E):
        if orbit[i] < 0:
            for k, h in enumerate(g.H):
                j = g.edge(int(h[a]), int(h[b]))
                orbit[j], shift[j] = count, k
            count += 1
    kernel = len(g.E)-rank_mod(g.edge_kernel())
    total, bounds = 0, []
    for c in characters(g.H):
        e = np.rint(np.angle(c)/(2*np.pi/3)).astype(int) % 3
        M = np.zeros((len(reps), len(g.reps)), np.int64)
        for a, (x, y) in enumerate(reps):
            for s, i, j in [(1, int(i), y) for i in g.nb[x]]+[(-1, x, int(i)) for i in g.nb[y]]:
                z = g.value(i, j)
                if z:
                    M[a, g.o[z[0]]] = (M[a, g.o[z[0]]]+s*power[e[g.h[z[0]]]]) % q
        K = np.zeros((g.v+len(g.tri), count), np.int64)
        for (a, b), t in g.ei.items():
            for r in (a, b):
                K[r, orbit[t]] = (K[r, orbit[t]]+power[e[shift[t]]]) % q
        for a, (x, y, z) in enumerate(g.tri):
            for t in (g.edge(x, y), g.edge(y, z), g.edge(x, z)):
                K[g.v+a, orbit[t]] = (K[g.v+a, orbit[t]]+power[e[shift[t]]]) % q
        thin = count-rank_mod(K)
        total += thin
        bounds.append(len(g.reps)-rank_mod(M)-thin-int(not e.any()))
    expected = len(g.E)-g.v-len(g.tri)+1
    print(f"G{n} k<={kernel} thin {total} expected {expected} bounds {sorted(bounds)}", flush=True)


for n in map(int, sys.argv[1:]):
    certify(n)
