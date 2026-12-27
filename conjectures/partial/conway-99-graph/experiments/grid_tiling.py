import argparse
import itertools
import sys
import time


def grid_adj():
    adj = [[False] * 9 for _ in range(9)]
    for p in range(9):
        for q in range(9):
            if p != q and (p // 3 == q // 3 or p % 3 == q % 3):
                adj[p][q] = True
    return adj


def grid_automorphisms():
    adj = grid_adj()
    out = set()
    for a in itertools.permutations(range(3)):
        for b in itertools.permutations(range(3)):
            out.add(tuple(3 * a[p // 3] + b[p % 3] for p in range(9)))
            out.add(tuple(3 * a[p % 3] + b[p // 3] for p in range(9)))
    out = sorted(out)
    for g in out:
        for p in range(9):
            for q in range(9):
                assert adj[p][q] == adj[g[p]][g[q]]
    return out


def check_graph(nbrs):
    n = len(nbrs)
    sets = [set(x) for x in nbrs]
    for u in range(n):
        if len(sets[u]) != 14 or u in sets[u]:
            return False
        for v in range(u + 1, n):
            c = len(sets[u] & sets[v])
            if c != (1 if v in sets[u] else 2):
                return False
    return True


def tiling_graph(grids, pi):
    adj = grid_adj()
    nbrs = [[] for _ in range(9 * grids)]
    for i in range(grids):
        for p in range(9):
            for q in range(9):
                if adj[p][q]:
                    nbrs[9 * i + p].append(9 * i + q)
            for j in range(grids):
                if j != i:
                    nbrs[9 * i + p].append(9 * j + pi[i][j][p])
    return nbrs


def cmd_linear(args):
    adj = grid_adj()
    aut = grid_automorphisms()
    index = {g: n for n, g in enumerate(aut)}
    n = len(aut)
    ident = index[tuple(range(9))]
    mul = [[index[tuple(aut[b][aut[a][p]] for p in range(9))] for a in range(n)] for b in range(n)]
    inv = [0] * n
    for a in range(n):
        for b in range(n):
            if mul[b][a] == ident:
                inv[a] = b
    cap = [0] * 81
    for p in range(9):
        for q in range(9):
            cap[9 * p + q] = 1 if p == q else (0 if adj[p][q] else 2)
    cells = [[9 * p + aut[g][p] for p in range(9)] for g in range(n)]
    special = [g for g in range(n) if all(cap[c] > 0 for c in cells[g])]
    print("automorphisms", n, "special", len(special),
          "fixed points of special", sorted(sum(1 for p in range(9) if aut[g][p] == p) for g in special))
    grids = args.grids
    pi = [[ident] * grids for _ in range(grids)]
    counts = {(i, j): [0] * 81 for i in range(grids) for j in range(i + 1, grids)}
    stats = {"nodes": 0, "solutions": 0, "deepest": 0}
    start = time.time()
    found = []

    def add(pair, g, undo):
        row = counts[pair]
        ok = True
        for c in cells[g]:
            row[c] += 1
            if row[c] > cap[c]:
                ok = False
        undo.append((pair, g))
        return ok

    def revert(undo):
        for pair, g in undo:
            row = counts[pair]
            for c in cells[g]:
                row[c] -= 1

    def triple(i, j, m, undo):
        s1 = mul[pi[m][i]][mul[pi[j][m]][pi[i][j]]]
        if not add((i, j), inv[s1], undo):
            return False
        s2 = mul[pi[j][i]][mul[pi[m][j]][pi[i][m]]]
        if not add((i, m), inv[s2], undo):
            return False
        s3 = mul[pi[i][j]][mul[pi[m][i]][pi[j][m]]]
        if not add((j, m), inv[s3], undo):
            return False
        return True

    def place(m, j):
        if stats["solutions"] >= args.limit or time.time() - start > args.seconds:
            return
        if m == grids:
            stats["solutions"] += 1
            found.append([[pi[a][b] for b in range(grids)] for a in range(grids)])
            return
        if j == m:
            place(m + 1, 1)
            return
        stats["deepest"] = max(stats["deepest"], m)
        for g in special:
            stats["nodes"] += 1
            pi[j][m] = g
            pi[m][j] = inv[g]
            undo = []
            ok = True
            for i in range(j):
                if not triple(i, j, m, undo):
                    ok = False
                    break
            if ok:
                place(m, j + 1)
            revert(undo)
        pi[j][m] = ident
        pi[m][j] = ident

    place(1, 1)
    elapsed = time.time() - start
    complete = stats["solutions"] < args.limit and elapsed <= args.seconds
    print("grids", grids, "nodes", stats["nodes"], "deepest grid reached", stats["deepest"],
          "solutions", stats["solutions"], "search complete", complete, "seconds", round(elapsed, 1))
    for sol in found[:1]:
        maps = [[aut[sol[a][b]] for b in range(grids)] for a in range(grids)]
        nbrs = tiling_graph(grids, maps)
        if grids == 11:
            print("first solution is a strongly regular graph with parameters (99,14,1,2):", check_graph(nbrs))


def cmd_general(args):
    from ortools.sat.python import cp_model
    adj = grid_adj()
    grids = args.grids
    model = cp_model.CpModel()
    e = {}
    for i in range(grids):
        for j in range(i + 1, grids):
            for p in range(9):
                for q in range(9):
                    e[i, j, p, q] = model.NewBoolVar("")
            for p in range(9):
                model.AddExactlyOne(e[i, j, p, q] for q in range(9))
            for q in range(9):
                model.AddExactlyOne(e[i, j, p, q] for p in range(9))

    def edge(i, p, k, w):
        return e[i, k, p, w] if i < k else e[k, i, w, p]

    products = 0
    for i in range(grids):
        for j in range(i + 1, grids):
            for p in range(9):
                for q in range(9):
                    terms = [e[i, j, p, q]]
                    terms += [e[i, j, r, q] for r in range(9) if adj[p][r]]
                    terms += [e[i, j, p, r] for r in range(9) if adj[q][r]]
                    for k in range(grids):
                        if k == i or k == j:
                            continue
                        for w in range(9):
                            a = edge(i, p, k, w)
                            b = edge(j, q, k, w)
                            z = model.NewBoolVar("")
                            model.AddImplication(z, a)
                            model.AddImplication(z, b)
                            model.AddBoolOr([a.Not(), b.Not(), z])
                            terms.append(z)
                            products += 1
                    if grids == 11:
                        model.Add(sum(terms) == 2)
                    else:
                        model.Add(sum(terms) <= 2)
    for j in range(1, grids):
        model.Add(e[0, j, 0, 0] == 1)
        model.AddBoolOr([e[0, j, 1, 1], e[0, j, 1, 4]])
    if args.isomorphisms:
        for i in range(grids):
            for j in range(i + 1, grids):
                for p in range(9):
                    for r in range(p + 1, 9):
                        for q in range(9):
                            for s in range(9):
                                if q != s and adj[p][r] != adj[q][s]:
                                    model.AddBoolOr([e[i, j, p, q].Not(), e[i, j, r, s].Not()])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    solver.parameters.log_search_progress = args.log
    print("grids", grids, "edge variables", len(e), "products", products, flush=True)
    start = time.time()
    status = solver.Solve(model)
    print("status", solver.StatusName(status), "seconds", round(time.time() - start, 1),
          "conflicts", solver.NumConflicts(), "branches", solver.NumBranches(), flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        pi = [[None] * grids for _ in range(grids)]
        for i in range(grids):
            for j in range(grids):
                if i != j:
                    pi[i][j] = [next(w for w in range(9) if solver.Value(edge(i, p, j, w))) for p in range(9)]
        nbrs = tiling_graph(grids, pi)
        if grids == 11:
            print("solution is a strongly regular graph with parameters (99,14,1,2):", check_graph(nbrs))
        if args.out:
            with open(args.out, "w") as f:
                for u in range(len(nbrs)):
                    for v in nbrs[u]:
                        if u < v:
                            f.write(f"{u} {v}\n")
            print("edges written to", args.out)


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    a = sub.add_parser("linear")
    a.add_argument("--grids", type=int, default=11)
    a.add_argument("--limit", type=int, default=1)
    a.add_argument("--seconds", type=float, default=600.0)
    a.set_defaults(func=cmd_linear)
    b = sub.add_parser("general")
    b.add_argument("--grids", type=int, default=11)
    b.add_argument("--seconds", type=float, default=600.0)
    b.add_argument("--workers", type=int, default=8)
    b.add_argument("--isomorphisms", action="store_true")
    b.add_argument("--log", action="store_true")
    b.add_argument("--out", default="")
    b.set_defaults(func=cmd_general)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
