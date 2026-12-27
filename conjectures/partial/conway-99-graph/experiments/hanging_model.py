import argparse
import itertools
import sys
import time


def points(k):
    return list(range(k))


def partner(p):
    return p ^ 1


def pair_vertices(k):
    out = []
    for p in range(k):
        for q in range(p + 1, k):
            if (p >> 1) != (q >> 1):
                out.append((p, q))
    return out


def need(w, p):
    if p in w:
        return 1
    if partner(p) in w:
        return 1
    return 2


def golay_generators():
    rows = [
        [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
        [0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 1],
        [0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 2],
        [0, 0, 0, 1, 0, 0, 2, 1, 0, 1, 2],
        [0, 0, 0, 0, 1, 0, 2, 2, 1, 0, 1],
        [0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 0],
    ]
    return rows


def golay_coset_graph():
    gens = golay_generators()
    n = 11
    code = set()
    for coeffs in itertools.product(range(3), repeat=6):
        word = [0] * n
        for c, g in zip(coeffs, gens):
            if c:
                for i in range(n):
                    word[i] = (word[i] + c * g[i]) % 3
        code.add(tuple(word))
    weights = sorted(set(sum(1 for x in w if x) for w in code))
    assert len(code) == 729 and weights[1] >= 5, weights
    def syndrome_key(vec):
        best = None
        for w in code:
            cand = tuple((a - b) % 3 for a, b in zip(vec, w))
            if best is None or cand < best:
                best = cand
        return best
    reps = {}
    order = []
    queue = [tuple([0] * n)]
    reps[syndrome_key(queue[0])] = 0
    order.append(queue[0])
    adj = {0: set()}
    head = 0
    while head < len(order):
        vec = order[head]
        vi = reps[syndrome_key(vec)]
        for i in range(n):
            for s in (1, 2):
                nv = list(vec)
                nv[i] = (nv[i] + s) % 3
                key = syndrome_key(tuple(nv))
                if key not in reps:
                    reps[key] = len(order)
                    order.append(key)
                    adj[reps[key]] = set()
                wi = reps[key]
                adj[vi].add(wi)
                adj[wi].add(vi)
        head += 1
    return adj


def rook_graph():
    adj = {}
    for a in range(3):
        for b in range(3):
            v = 3 * a + b
            adj[v] = set()
            for c in range(3):
                for d in range(3):
                    if (a == c) != (b == d):
                        adj[v].add(3 * c + d)
    return adj


def check_srg(adj, k, lam, mu):
    verts = sorted(adj, key=repr)
    for v in verts:
        if len(adj[v]) != k:
            return False
    for v in verts:
        for w in verts:
            if repr(v) >= repr(w):
                continue
            c = len(adj[v] & adj[w])
            if w in adj[v]:
                if c != lam:
                    return False
            elif c != mu:
                return False
    return True


def hang(adj, root):
    k = len(adj[root])
    nb = sorted(adj[root])
    label = {}
    used = set()
    idx = 0
    for a in nb:
        if a in used:
            continue
        b = next(iter(adj[a] & adj[root]))
        label[a] = 2 * idx
        label[b] = 2 * idx + 1
        used.add(a)
        used.add(b)
        idx += 1
    pv = pair_vertices(k)
    pair_of = {}
    for v in adj:
        if v == root or v in label:
            continue
        common = sorted(label[x] for x in adj[v] & adj[root])
        assert len(common) == 2
        pair_of[v] = tuple(common)
    assert sorted(pair_of.values()) == pv
    inv = {p: v for v, p in pair_of.items()}
    edges = set()
    for v, p in pair_of.items():
        for w in adj[v]:
            if w in pair_of:
                q = pair_of[w]
                if p < q:
                    edges.add((p, q))
    for v, p in pair_of.items():
        for x in adj[v]:
            if x in label:
                assert label[x] in p
    return k, edges, inv


def check_model(k, edges):
    pv = pair_vertices(k)
    nbr = {p: set() for p in pv}
    for p, q in edges:
        nbr[p].add(q)
        nbr[q].add(p)
    for w in pv:
        for p in range(k):
            cnt = sum(1 for q in nbr[w] if p in q)
            if cnt != need(w, p):
                return False
    for i, p in enumerate(pv):
        for q in pv[i + 1:]:
            s = len(set(p) & set(q))
            c = len(nbr[p] & nbr[q])
            target = (1 if q in nbr[p] else 2) - s
            if c != target:
                return False
    return True


def model_to_graph(k, edges):
    pv = pair_vertices(k)
    names = [("u", 0)] + [("pt", p) for p in range(k)] + [("pr", p) for p in pv]
    adj = {n: set() for n in names}
    def link(a, b):
        adj[a].add(b)
        adj[b].add(a)
    for p in range(k):
        link(("u", 0), ("pt", p))
        if p % 2 == 0:
            link(("pt", p), ("pt", p + 1))
    for w in pv:
        link(("pt", w[0]), ("pr", w))
        link(("pt", w[1]), ("pr", w))
    for p, q in edges:
        link(("pr", p), ("pr", q))
    return adj


class Cnf:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, clause):
        self.clauses.append(list(clause))

    def counter(self, lits, top):
        outs = []
        prev = []
        for x in lits:
            cur = []
            for j in range(1, top + 1):
                if j > len(prev) + 1:
                    break
                s = self.new()
                cur.append(s)
                if j <= len(prev):
                    self.add([-prev[j - 1], s])
                    if j == 1:
                        self.add([-x, s])
                        self.add([-s, prev[0], x])
                    else:
                        self.add([-x, -prev[j - 2], s])
                        self.add([-s, prev[j - 1], x])
                        self.add([-s, prev[j - 1], prev[j - 2]])
                else:
                    if j == 1:
                        self.add([-x, s])
                        self.add([-s, x])
                    else:
                        self.add([-x, -prev[j - 2], s])
                        self.add([-s, x])
                        self.add([-s, prev[j - 2]])
            prev = cur
        outs = prev
        return outs

    def exactly(self, lits, n):
        outs = self.counter(lits, n + 1)
        if n >= 1:
            if len(outs) < n:
                self.add([])
                return
            self.add([outs[n - 1]])
        if len(outs) >= n + 1:
            self.add([-outs[n]])


def point_symmetry(k, sym):
    if sym == "z2":
        return [p ^ 1 for p in range(k)]
    if sym == "z3fix":
        perm = list(range(k))
        for base in (2, 8):
            for j in range(3):
                for side in (0, 1):
                    perm[base + 2 * j + side] = base + 2 * ((j + 1) % 3) + side
        return perm
    if sym == "z7":
        return [(p + 2) % k for p in range(k)]
    return None


def build_cnf(k, grid=False, extra_units=None, sym=None):
    pv = pair_vertices(k)
    index = {p: i for i, p in enumerate(pv)}
    cnf = Cnf()
    perm = point_symmetry(k, sym)
    def act(p):
        return tuple(sorted((perm[p[0]], perm[p[1]])))
    def canon(p, q):
        best = (p, q) if p < q else (q, p)
        if perm is None:
            return best
        a, b = act(p), act(q)
        while True:
            cand = (a, b) if a < b else (b, a)
            if cand == ((p, q) if p < q else (q, p)):
                break
            if cand < best:
                best = cand
            a, b = act(a), act(b)
        return best
    evar = {}
    rep = {}
    for i, p in enumerate(pv):
        for q in pv[i + 1:]:
            c = canon(p, q)
            if c not in evar:
                evar[c] = cnf.new()
            rep[(p, q)] = evar[c]
    def e(p, q):
        return rep[(p, q)] if p < q else rep[(q, p)]
    for w in pv:
        if perm is not None and min(w, act(w), act(act(w)), act(act(act(w))), act(act(act(act(w)))), act(act(act(act(act(w))))), act(act(act(act(act(act(w))))))) != w:
            continue
        for p in range(k):
            lits = [e(w, q) for q in pv if q != w and p in q]
            cnf.exactly(lits, need(w, p))
    for i, p in enumerate(pv):
        for q in pv[i + 1:]:
            if canon(p, q) != (p, q):
                continue
            s = len(set(p) & set(q))
            ands = []
            for r in pv:
                if r == p or r == q:
                    continue
                t = cnf.new()
                a, b = e(p, r), e(q, r)
                cnf.add([-t, a])
                cnf.add([-t, b])
                cnf.add([t, -a, -b])
                ands.append(t)
            outs = cnf.counter(ands, 3 - s)
            x = e(p, q)
            lo = 1 - s
            hi = 2 - s
            if len(outs) > hi:
                cnf.add([-outs[hi]])
            if lo >= 1:
                cnf.add([outs[lo - 1]])
            if hi >= 1:
                cnf.add([x, outs[hi - 1]])
            if len(outs) > lo:
                cnf.add([-x, -outs[lo]])
    if grid:
        cnf.add([e((0, 2), (0, 3))])
        cnf.add([e((1, 2), (1, 3))])
        cnf.add([e((0, 2), (1, 2))])
        cnf.add([e((0, 3), (1, 3))])
    for lit in extra_units or []:
        cnf.add([lit])
    return cnf, evar


def cmd_control(args):
    rook = rook_graph()
    assert check_srg(rook, 4, 1, 2)
    k, edges, _ = hang(rook, 0)
    print("rook k", k, "model ok", check_model(k, edges))
    assert check_srg(model_to_graph(k, edges), 4, 1, 2)
    g = golay_coset_graph()
    print("golay vertices", len(g), "srg", check_srg(g, 22, 1, 2))
    k, edges, _ = hang(g, 0)
    print("golay k", k, "pairs", len(pair_vertices(k)), "model ok", check_model(k, edges))
    assert check_srg(model_to_graph(k, edges), 22, 1, 2)


def cmd_solve(args):
    from pysat.solvers import Solver
    t0 = time.time()
    cnf, evar = build_cnf(args.k, grid=args.grid, sym=args.sym)
    print("vars", cnf.nv, "clauses", len(cnf.clauses), "build", round(time.time() - t0, 1), flush=True)
    solver = Solver(name=args.solver, bootstrap_with=cnf.clauses)
    t0 = time.time()
    if args.budget:
        solver.conf_budget(args.budget)
        res = solver.solve_limited(expect_interrupt=False)
    else:
        res = solver.solve()
    print("result", res, "time", round(time.time() - t0, 1), flush=True)
    if res:
        model = set(l for l in solver.get_model() if l > 0)
        pv = pair_vertices(args.k)
        cnf2, _ = build_cnf(args.k, sym=args.sym)
        edges = set()
        perm = point_symmetry(args.k, args.sym)
        for pq, v in evar.items():
            if v in model:
                a, b = pq
                while True:
                    edges.add((a, b) if a < b else (b, a))
                    if perm is None:
                        break
                    a = tuple(sorted((perm[a[0]], perm[a[1]])))
                    b = tuple(sorted((perm[b[0]], perm[b[1]])))
                    if ((a, b) if a < b else (b, a)) == pq:
                        break
        print("model check", check_model(args.k, edges))
        print("srg check", check_srg(model_to_graph(args.k, edges), args.k, 1, 2))


def cmd_dimacs(args):
    cnf, _ = build_cnf(args.k, grid=args.grid)
    out = open(args.out, "w") if args.out else sys.stdout
    out.write(f"p cnf {cnf.nv} {len(cnf.clauses)}\n")
    for c in cnf.clauses:
        out.write(" ".join(map(str, c)) + " 0\n")
    if args.out:
        out.close()


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("control").set_defaults(fn=cmd_control)
    s = sub.add_parser("solve")
    s.add_argument("--k", type=int, default=14)
    s.add_argument("--grid", action="store_true")
    s.add_argument("--solver", default="cadical195")
    s.add_argument("--sym", default=None)
    s.add_argument("--budget", type=int, default=0)
    s.set_defaults(fn=cmd_solve)
    d = sub.add_parser("dimacs")
    d.add_argument("--k", type=int, default=14)
    d.add_argument("--grid", action="store_true")
    d.add_argument("--out", default="")
    d.set_defaults(fn=cmd_dimacs)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
