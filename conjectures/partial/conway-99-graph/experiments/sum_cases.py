import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
LEAN = ROOT / "conjectures/partial/conway-99-graph/lean/Conway99"
SCRATCH = ROOT / ".scratch"
DEPTH = 6

HELPER = """import Conway99.SumSearch
open Conway99.SumSearch
def kids (states : List (List (List ℕ))) : List (List (List ℕ)) := states.map fun rows => step rows
def grow (states : List (List (List ℕ))) (ch : List (List (List ℕ))) : List (List (List ℕ)) :=
  (states.zip ch).flatMap fun p => p.2.map fun r => p.1 ++ [r]
def s0 : List (List (List ℕ)) := [[]]
def c0 := kids s0
def s1 := grow s0 c0
def c1 := kids s1
def s2 := grow s1 c1
def c2 := kids s2
def s3 := grow s2 c2
def c3 := kids s3
def s4 := grow s3 c3
def c4 := kids s4
def s5 := grow s4 c4
def c5 := kids s5
#eval IO.println (toString c0)
#eval IO.println (toString c1)
#eval IO.println (toString c2)
#eval IO.println (toString c3)
#eval IO.println (toString c4)
#eval IO.println (toString c5)
"""

HEADER = """module

public import Conway99.SumRows

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Conway99

namespace SumSearch

"""

FOOTER = """end SumSearch

end Conway99
"""

SIMPSET = "List.any_cons, List.any_nil, List.cons_append, List.nil_append, Bool.or_false"


def lit(row):
    return "[" + ", ".join(str(x) for x in row) + "]"


def lits(rows):
    if not rows:
        return "[]"
    return "[" + ",\n      ".join(lit(r) for r in rows) + "]"


def state(rows):
    return "[row0" + "".join(",\n    " + lit(r) for r in rows[1:]) + "]"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--files", type=int, default=8)
    args = ap.parse_args()
    SCRATCH.mkdir(exist_ok=True)
    helper = SCRATCH / "sum_cases_helper.lean"
    helper.write_text(HELPER)
    out = subprocess.run(["lake", "env", "lean", "-M", "4000", str(helper)], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout
    lists = []
    depth = 0
    start = 0
    for pos, ch in enumerate(out):
        if ch == "[":
            if depth == 0:
                start = pos
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                lists.append(eval(re.sub(r"\s+", " ", out[start:pos + 1])))
    assert len(lists) == DEPTH
    assert len(lists[0]) == 1 and len(lists[0][0]) == 1
    row0 = lists[0][0][0]
    levels = [[((), [row0])]]
    for k in range(1, DEPTH):
        assert len(lists[k]) == len(levels[-1])
        nxt = []
        for (path, rows), children in zip(levels[-1], lists[k]):
            for i, child in enumerate(children):
                nxt.append((path + (i,), rows + [child]))
        levels.append(nxt)
    kids = [dict() for _ in range(DEPTH)]
    for k in range(1, DEPTH):
        for (path, rows), children in zip(levels[k - 1], lists[k]):
            kids[k][path] = children
    seconds = lists[1][0]
    text = "module\n\npublic import Conway99.SumSearch\n\n@[expose] public section\nset_option autoImplicit false\n\nnamespace Conway99\n\nnamespace SumSearch\n\n"
    text += f"def row0 : List ℕ := {lit(row0)}\n\n"
    text += "def secondRows : List (List ℕ) :=\n  [" + ",\n    ".join(lit(r) for r in seconds) + "]\n\n"
    text += FOOTER
    (LEAN / "SumRows.lean").write_text(text)
    folder = LEAN / "SumCases"
    folder.mkdir(exist_ok=True)
    for old in folder.glob("*.lean"):
        old.unlink()
    bodies = [HEADER for _ in range(args.files)]
    count = 0

    def add(body):
        nonlocal count
        bodies[count % args.files] += body
        count += 1

    def name(prefix, path):
        return prefix + "_".join(str(i) for i in path)

    for k in range(2, DEPTH):
        for path, rows in levels[k - 1]:
            children = kids[k][path]
            add(f"theorem st{name('', path)} : step {state(rows)} =\n    {lits(children)} := by\n  decide +kernel\n\n")
    for path, rows in levels[DEPTH - 1]:
        add(f"theorem leaf{name('', path)} : dfs {16 - DEPTH} {state(rows)} = false := by\n  decide +kernel\n\n")
    names = []
    for k in range(args.files):
        nm = "Rows" + chr(ord("A") + k)
        names.append(nm)
        (folder / f"{nm}.lean").write_text(bodies[k] + FOOTER)
    alls = "module\n\n" + "".join(f"public import Conway99.SumCases.{n}\n" for n in names)
    alls += "\n@[expose] public section\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 4000000\n\nnamespace Conway99\n\nnamespace SumSearch\n\n"
    alls += "theorem step_nil : step [] = [row0] := by decide +kernel\n\n"
    alls += "theorem step_one : step [row0] = secondRows := by decide +kernel\n\n"
    for k in range(DEPTH - 1, 1, -1):
        for path, rows in levels[k - 1]:
            children = kids[k][path]
            st = state(rows)
            fuel = 16 - len(rows)
            alls += f"theorem no{name('', path)} : dfs {fuel} {st} = false := by\n"
            alls += f"  have h : dfs {fuel} {st} =\n      ((step {st}).any fun r =>\n        dfs {fuel - 1} ({st} ++ [r])) := rfl\n"
            alls += f"  rw [h, st{name('', path)}]\n"
            if children:
                prefix = "leaf" if k == DEPTH - 1 else "no"
                lemmas = ", ".join(name(prefix, path + (i,)) for i in range(len(children)))
                alls += f"  simp only [{SIMPSET},\n    {lemmas}]\n\n"
            else:
                alls += "  rfl\n\n"
    alls += "theorem second_false : ∀ r ∈ secondRows, dfs 14 [row0, r] = false := by\n  intro r hr\n"
    alls += "  simp only [secondRows, List.mem_cons, List.not_mem_nil, or_false] at hr\n"
    alls += "  rcases hr with " + " | ".join(["rfl"] * len(seconds)) + "\n"
    for i in range(len(seconds)):
        alls += f"  · exact no{i}\n"
    alls += "\n" + FOOTER
    (folder / "Rows.lean").write_text(alls)
    sizes = " ".join(str(len(level)) for level in levels)
    print(f"states per level {sizes} kernel lemmas {count} files {args.files}")


if __name__ == "__main__":
    main()
