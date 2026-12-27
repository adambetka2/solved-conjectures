import argparse
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
LEAN = ROOT / "conjectures/partial/conway-99-graph/lean/Conway99"
SCRATCH = ROOT / ".scratch"

GROUPS = {
    "seven": {
        "folder": "SevenSearch",
        "import": "Conway99.SevenSpec",
        "namespace": "SevenGram",
        "rows": 12,
        "chains": [
            [("Pattern034", "spec2 0 3 4"), ("Pattern025", "spec2 0 2 5"),
             ("Pattern232", "spec2 2 3 2"), ("Pattern331", "spec2 3 3 1")],
            [("Traceless", "spec1"), ("Pattern016", "spec2 0 1 6"), ("Pattern115", "spec2 1 1 5"),
             ("Pattern124", "spec2 1 2 4"), ("Pattern133", "spec2 1 3 3"),
             ("Pattern223", "spec2 2 2 3")],
        ],
    },
    "nine": {
        "folder": "NineSearch",
        "import": "Conway99.NineSpec",
        "namespace": "NineGram",
        "rows": 11,
        "chains": [
            [("Cyclic", "spec9")],
        ],
    },
    "line": {
        "folder": "LineSearch",
        "import": "Conway99.LineSpec",
        "namespace": "LineGram",
        "rows": 10,
        "chains": [
            [("Triple0None", "specL 0 0"), ("Triple1None", "specL 1 0"),
             ("Triple1First", "specL 1 1"), ("Triple2None", "specL 2 0"),
             ("Triple2First", "specL 2 1"), ("Triple2Second", "specL 2 2")],
            [("Triple1Second", "specL 1 2"), ("Triple1Third", "specL 1 4"),
             ("Triple1All", "specL 1 7"), ("Triple2Third", "specL 2 4"),
             ("Triple2All", "specL 2 7")],
        ],
    },
    "plane": {
        "folder": "PlaneSearch",
        "import": "Conway99.PlaneSpec",
        "namespace": "PlaneGram",
        "rows": 11,
        "chains": [
            [("Zeros4", "specP 4 7"), ("Zeros3", "specP 3 6")],
            [("Zeros1", "specP 1 4"), ("Zeros2", "specP 2 5")],
        ],
    },
}

HELPER = """import {imp}
set_option autoImplicit false
open Conway99 GramSearch {ns}

partial def stats (S : Spec) (f s : Nat) (st : State) : Nat × Nat × Bool :=
  if f = 0 then (1, 0, true) else
  let cl := (allowed S st s).foldl (fun acc l => acc * l.length) 1
  let sc := succ S st s
  sc.foldl (fun (acc : Nat × Nat × Bool) o =>
    match o with
    | none => (acc.1, acc.2.1, true)
    | some st' =>
      let r := stats S (f - 1) (s + 1) st'
      (acc.1 + r.1, acc.2.1 + r.2.1, acc.2.2 || r.2.2)) (1, cl, false)

partial def emitNode (S : Spec) (f s : Nat) (st : State) (path : String) : IO Unit := do
  let kids := succ S st s
  let ws := kids.map fun o =>
    match o with
    | none => (0, 0, true)
    | some k => stats S (f - 1) (s + 1) k
  IO.println (s!"NODE {{path}} {{s}} {{f}} " ++
    " ".intercalate (ws.map fun w => s!"{{w.1}}:{{w.2.1}}:{{w.2.2}}"))
  let mut j := 0
  for (o, w) in kids.zip ws do
    if {scale_nodes} * w.1 + {scale_cands} * w.2.1 > {limit} then
      match o with
      | some k => emitNode S (f - 1) (s + 1) k (path ++ "_" ++ toString j)
      | none => pure ()
    j := j + 1

def emit (name : String) (S : Spec) : IO Unit := do
  IO.println s!"CASE {{name}}"
  emitNode S S.n 0 init "r"

{emits}
"""

HEAD = """module

public import {imp}

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace {ns}

namespace {name}

open GramSearch

"""

TAIL = """
end {name}

end {ns}

end Conway99
"""

SCALE_NODES = 2380
SCALE_CANDS = 9
UNIT = 100000


def cost(nodes, cands):
    return (SCALE_NODES * nodes + SCALE_CANDS * cands) / UNIT


def run_helper(group, cases, limit):
    emits = "\n".join(f'#eval emit "{name}" ({spec})' for name, spec in cases)
    src = HELPER.format(imp=group["import"], ns=group["namespace"], emits=emits,
                        scale_nodes=SCALE_NODES, scale_cands=SCALE_CANDS,
                        limit=int(limit * UNIT))
    SCRATCH.mkdir(exist_ok=True)
    helper = SCRATCH / "gram_cases_helper.lean"
    helper.write_text(src)
    out = subprocess.run(["lake", "env", "lean", "-M", "4000", str(helper)], cwd=ROOT,
                         capture_output=True, text=True, timeout=7200)
    helper.unlink()
    if out.returncode != 0:
        raise SystemExit(out.stdout + out.stderr)
    return out.stdout


def parse(text):
    cases = {}
    current = None
    for line in text.splitlines():
        if line.startswith("CASE "):
            current = {}
            cases[line.split()[1]] = current
        elif line.startswith("NODE "):
            parts = line.split()
            kids = []
            for item in parts[4:]:
                nodes, cands, flag = item.split(":")
                kids.append((int(nodes), int(cands), flag == "true"))
            current[parts[1]] = (int(parts[2]), int(parts[3]), kids)
    return cases


def segments(kids, limit):
    out = []
    start = None
    acc = 0.0
    for j, (nodes, cands, _) in enumerate(kids):
        c = cost(nodes, cands)
        if c > limit:
            if start is not None:
                out.append(("light", start, j - start))
                start = None
            out.append(("heavy", j, 1))
            continue
        if start is not None and acc + c > limit:
            out.append(("light", start, j - start))
            start = None
        if start is None:
            start = j
            acc = 0.0
        acc += c
    if start is not None:
        out.append(("light", start, len(kids) - start))
    return out


def ident(path):
    return path[1:]


def path_list(path):
    items = path.split("_")[1:]
    return "[" + ", ".join(items) + "]"


def render_nodes(spec, tree, paths, limit):
    lines = []
    count = 0
    total = 0.0
    for path in sorted(paths, key=lambda p: (-len(p.split("_")), p)):
        depth, fuel, kids = tree[path]
        if any(flag for _, _, flag in kids):
            raise SystemExit(f"search does not close at {path}")
        segs = segments(kids, limit)
        plist = path_list(path)
        kidlist = f"(expand ({spec}) {depth} (nodeAt ({spec}) {plist}))"
        pred = f"(dfsOpt ({spec}) {fuel - 1} {depth + 1})"
        terms = []
        for k, (kind, a, n) in enumerate(segs):
            last = k + 1 == len(segs)
            if kind == "light":
                lemma = f"c{ident(path)}x{k}"
                if last:
                    stmt = f"({kidlist}.drop {a}).any {pred} = false"
                else:
                    stmt = f"(({kidlist}.drop {a}).take {n}).any {pred} = false"
                lines.append(f"theorem {lemma} :\n    {stmt} := by\n  decide +kernel\n")
                count += 1
                total += sum(cost(x, y) for x, y, _ in kids[a:a + n])
                terms.append((a, n, lemma))
            else:
                child = f"n{ident(path)}_{a}"
                terms.append((a, n, f"(heavy_step ({spec}) {plist} {a} {fuel - 1} {child})"))
        if not segs or segs[-1][0] == "heavy":
            lemma = f"t{ident(path)}"
            stmt = f"({kidlist}.drop {len(kids)}).any {pred} = false"
            lines.append(f"theorem {lemma} :\n    {stmt} := by\n  decide +kernel\n")
            count += 1
            chain = lemma
            rest = terms
        else:
            chain = terms[-1][2]
            rest = terms[:-1]
        for a, n, term in reversed(rest):
            chain = f"any_drop_split _ _ {a} {n} {term}\n      ({chain})"
        lines.append(
            f"theorem n{ident(path)} :\n    dfsOpt ({spec}) {fuel} {depth} (nodeAt ({spec}) {plist}) = false :=\n"
            f"  node_of_kids ({spec}) {plist} {fuel - 1}\n    ({chain})\n")
    return lines, count, total


def render(group, name, spec, tree, prev, limit):
    lines, count, total = render_nodes(spec, tree, list(tree), limit)
    lines.append(f"theorem search : dfs ({spec}) {group['rows']} 0 init = false :=\n  dfs_of_root _ _ n\n")
    body = HEAD.format(imp=prev, ns=group["namespace"], name=name) + "\n".join(lines) + \
        TAIL.format(ns=group["namespace"], name=name)
    return body, count, len(tree), total


def subtree_cost(tree, top, limit):
    total = 0.0
    for path, (_, _, kids) in tree.items():
        if path == top or path.startswith(top + "_"):
            total += sum(cost(x, y) for x, y, _ in kids if cost(x, y) <= limit)
    return total


def render_split(group, name, spec, tree, prev, limit, parts, chains):
    sizes = {}
    for p in tree:
        sizes[len(p.split("_"))] = sizes.get(len(p.split("_")), 0) + 1
    level = next((n for n in sorted(sizes) if sizes[n] >= 2 * parts), max(sizes))
    tops = sorted((p for p in tree if len(p.split("_")) == level),
                  key=lambda top: -subtree_cost(tree, top, limit))
    upper = [p for p in tree if len(p.split("_")) < level]
    bins = [[] for _ in range(parts)]
    load = [0.0] * parts
    for top in tops:
        k = load.index(min(load))
        bins[k].append(top)
        load[k] += subtree_cost(tree, top, limit)
    folder = LEAN / group["folder"]
    ends = [prev] * chains
    report = []
    for k, tops_k in enumerate(bins):
        paths = [p for p in tree if any(p == top or p.startswith(top + "_") for top in tops_k)]
        lines, count, total = render_nodes(spec, tree, paths, limit)
        part = f"{name}{chr(ord('A') + k)}"
        chain = k % chains
        body = HEAD.format(imp=ends[chain], ns=group["namespace"], name=name) + "\n".join(lines) + \
            TAIL.format(ns=group["namespace"], name=name)
        (folder / f"{part}.lean").write_text(body)
        ends[chain] = f"Conway99.{group['folder']}.{part}"
        report.append(f"{ends[chain]}: kernel lemmas {count} estimate {total:.0f}s")
    lines, count, total = render_nodes(spec, tree, upper, limit)
    lines.append(f"theorem search : dfs ({spec}) {group['rows']} 0 init = false :=\n  dfs_of_root _ _ n\n")
    imports = "\npublic import ".join(dict.fromkeys(ends))
    body = HEAD.format(imp=imports, ns=group["namespace"], name=name) + "\n".join(lines) + \
        TAIL.format(ns=group["namespace"], name=name)
    (folder / f"{name}.lean").write_text(body)
    report.append(f"Conway99.{group['folder']}.{name}: kernel lemmas {count} estimate {total:.0f}s")
    return report


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", default="seven")
    ap.add_argument("--limit", type=float, default=2.0)
    ap.add_argument("--parts", type=int, default=1)
    ap.add_argument("--chains", type=int, default=1)
    ap.add_argument("--reuse", action="store_true")
    args = ap.parse_args()
    group = GROUPS[args.group]
    cases = [c for chain in group["chains"] for c in chain]
    cache = SCRATCH / f"gram_cases_{args.group}_{args.limit}.txt"
    if args.reuse and cache.exists():
        text = cache.read_text()
    else:
        text = run_helper(group, cases, args.limit)
        cache.write_text(text)
    trees = parse(text)
    folder = LEAN / group["folder"]
    folder.mkdir(exist_ok=True)
    for chain in group["chains"]:
        prev = group["import"]
        for name, spec in chain:
            module = f"Conway99.{group['folder']}.{name}"
            if args.parts > 1:
                for line in render_split(group, name, spec, trees[name], prev, args.limit,
                                         args.parts, args.chains):
                    print(line)
            else:
                body, count, nodes, total = render(group, name, spec, trees[name], prev, args.limit)
                (folder / f"{name}.lean").write_text(body)
                print(f"{module}: expanded nodes {nodes} kernel lemmas {count} estimate {total:.0f}s")
            prev = module


if __name__ == "__main__":
    main()
