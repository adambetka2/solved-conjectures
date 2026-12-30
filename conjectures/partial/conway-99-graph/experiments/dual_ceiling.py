import argparse

import numpy as np

import sister_graphs as sg

NAMES = ["U", "row1", "rowE", "rowF", "thin", "triangle"]
STAGES = {"rows": 4, "rows and thin edges": 5, "rows, thin edges and triangles": 6}


def measure(n):
    g = sg.Graph(n)
    v, d, N, E, A = g.v, g.d, len(g.S), len(g.E), g.A.astype(float)
    s, ed, reps, h = np.array(g.S), np.array(g.E), np.array(g.reps), len(g.H)

    def lift(c):
        M = np.zeros((c.shape[1], v, v))
        for a, b in ((0, 1), (2, 3)):
            M[:, s[:, a], s[:, b]] = M[:, s[:, b], s[:, a]] = c.T/2
        return M

    def push(M):
        return sum(M[:, s[:, a], s[:, b]]+M[:, s[:, b], s[:, a]] for a, b in ((0, 1), (2, 3))).T/2

    unit = np.zeros((N, len(reps)))
    unit[reps, np.arange(len(reps))] = 1
    X = lift(unit)
    AX = A@X
    half = (AX+AX.transpose(0, 2, 1))/2
    AXA = AX@A
    U = push((d-2)*X-half-AXA)
    edge, row = (AXA+half)[:, ed[:, 0], ed[:, 1]].T, X.sum(1).T

    def from_edges(b):
        M = np.zeros((b.shape[1], v, v))
        M[:, ed[:, 0], ed[:, 1]] = M[:, ed[:, 1], ed[:, 0]] = b.T/2
        AM = A@M
        return push(AM@A+(AM+AM.transpose(0, 2, 1))/2)

    def from_rows(b):
        M = b.T[:, :, None]*np.ones((1, 1, v))
        return push((M+M.transpose(0, 2, 1))/2)

    inc, tri = np.zeros((v, E)), np.zeros((len(g.tri), E))
    for (x, y), t in g.ei.items():
        inc[x, t] = inc[y, t] = 1
    for t, (x, y, z) in enumerate(g.tri):
        tri[t, [g.edge(x, y), g.edge(y, z), g.edge(x, z)]] = 1
    project = lambda B: B@np.linalg.pinv(B)
    stars, both = project(inc.T), project(np.vstack([inc, tri]).T)
    w, V = np.linalg.eigh(A)
    lam = np.round(w).astype(int)
    vertex = [V[:, lam == l]@V[:, lam == l].T for l in sorted(set(lam))[::-1]]
    ops = [U]+[from_rows(P@row) for P in vertex]+[from_edges((np.eye(E)-both)@edge), from_edges((both-stars)@edge)]
    T = np.array([h*o[reps, np.arange(len(reps))].sum() for o in ops])
    G = np.array([[h*(a*b).sum() for b in ops] for a in ops])
    return N, T, G


def star(d, n, lam, m):
    c, sites = d-2, n-1-d
    r = (sites-1+(d-3)*lam)/4
    third = -(d/2)*c*(1+lam)/sites
    joined = (lam-1)*(d+lam)-2*lam+2*((lam-1)*lam-d)+third
    q = 4*(d+lam)**2*(2*n-2*(d-lam))-16*(d+lam)*(d-lam)*(d+2*lam)+4*(12*c*(d/2+lam)-4*joined)
    return m*r, m*r*r, m*r*(q/(128*r)-2*r)


def model(d, n, pos, neg, scale):
    c, N, e, t = d-2, n*d*(d-2)//8, n*d//2, n*d//6
    r = (1+4*c)**.5
    E, F = star(d, n, (r-1)/2, pos), star(d, n, -(r+1)/2, neg)
    top = d*(d-2)/2
    thin, tri = e-n-t+1, t-1
    x, y = (c*c-1-.92*c)/4*scale["thin"], (c*c+3*c+2-.92*c)/4*scale["triangle"]
    T = np.array([(c-2)*N, top, E[0], F[0], thin*x, tri*y])
    G = np.zeros((6, 6))
    G[0, 0] = N*(1.5*c*c-.75*c+7+scale["U"])
    for i, q in ((1, (top, top**2, -c*d*top)), (2, E), (3, F)):
        G[i, i], G[0, i], G[i, 0] = q[1], q[2], q[2]
    G[4, 4], G[5, 5] = thin*x*x*scale["thin2"], tri*y*y*scale["triangle2"]
    G[0, 4] = G[4, 0] = thin*x*c*scale["Uthin"]
    G[0, 5] = G[5, 0] = tri*y*c*scale["Utriangle"]
    return N, T, G


def scales(n):
    N, T, G = measure(n)
    M = model(22, 243, 132, 110, dict.fromkeys(["thin", "triangle", "thin2", "triangle2", "Uthin", "Utriangle"], 1.0) | {"U": 0.0})
    s = {"U": G[0, 0]/N-M[2][0, 0]/N, "thin": T[4]/M[1][4], "triangle": T[5]/M[1][5]}
    s |= {"thin2": G[4, 4]*1540/T[4]**2, "triangle2": G[5, 5]*890/T[5]**2, "Uthin": G[0, 4]/T[4]/20, "Utriangle": G[0, 5]/T[5]/20}
    return s, N, T, G, M


def kernel(N, T, G, k):
    return N-T[:k]@np.linalg.solve(G[:k, :k], T[:k])


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("graph", type=int, choices=range(1, 9))
    n = a.parse_args().graph
    s, N, T, G, M = scales(n)
    print(f"G{n} bound on p", {k: round(kernel(N, T, G, i)-1541) for k, i in STAGES.items()})
    print("  star pairings, formula over measured", [round(M[2][0, i]/G[0, i], 3) for i in (1, 2, 3)])
    print("  ceiling for m at 99", {k: round(kernel(*model(14, 99, 54, 44, s), i)-66) for k, i in STAGES.items()})
    for P, K in ((0, 0), (0, 3118), (849, 3118)):
        z = s | {"U": (.75*P+3*(K-P)+3*P)/2079}
        print(f"  with {P} prisms and {K} cubes", {k: round(kernel(*model(14, 99, 54, 44, z), i)-66) for k, i in STAGES.items()})
