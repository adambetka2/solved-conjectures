import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
LEAN = ROOT / "conjectures/partial/conway-99-graph/lean/Conway99"
SCRATCH = ROOT / ".scratch"

HELPER = """import Conway99.SixSearch
open Conway99.SixSearch
def thirds : List (List ℕ) := (step []).flatMap fun r => (step [r]).flatMap fun r' => step [r, r']
#eval IO.println (toString (step []))
#eval IO.println (toString ((step []).flatMap fun r => step [r]))
#eval IO.println (toString thirds)
#eval IO.println (toString ((step []).flatMap fun r => (step [r]).flatMap fun r' =>
  (step [r, r']).map fun t => step [r, r', t]))
#eval IO.println (toString ((step []).flatMap fun r => (step [r]).flatMap fun r' =>
  (step [r, r']).flatMap fun t => (step [r, r', t]).map fun f => step [r, r', t, f]))
"""

HEADER = """module

public import Conway99.SixRows

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Conway99

namespace SixSearch

"""

FOOTER = """end SixSearch

end Conway99
"""


def lit(row):
    return "[" + ", ".join(str(x) for x in row) + "]"


def lits(rows):
    if not rows:
        return "[]"
    return "[" + ",\n      ".join(lit(r) for r in rows) + "]"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--files", type=int, default=8)
    args = ap.parse_args()
    SCRATCH.mkdir(exist_ok=True)
    helper = SCRATCH / "six_cases_helper.lean"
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
    assert len(lists) == 5
    row0, row1 = lists[0][0], lists[1][0]
    thirds, fourths, flat = lists[2], lists[3], lists[4]
    assert len(thirds) == len(fourths)
    assert len(flat) == sum(len(f) for f in fourths)
    fifths = []
    pos = 0
    for f in fourths:
        fifths.append(flat[pos:pos + len(f)])
        pos += len(f)
    rows = "module\n\npublic import Conway99.SixSearch\n\n@[expose] public section\nset_option autoImplicit false\n\nnamespace Conway99\n\nnamespace SixSearch\n\n"
    rows += f"def row0 : List ℕ := {lit(row0)}\n\ndef row1 : List ℕ := {lit(row1)}\n\n"
    rows += "def thirdRows : List (List ℕ) :=\n  [" + ",\n    ".join(lit(r) for r in thirds) + "]\n\n"
    rows += FOOTER
    (LEAN / "SixRows.lean").write_text(rows)
    folder = LEAN / "SixCases"
    folder.mkdir(exist_ok=True)
    for old in folder.glob("*.lean"):
        old.unlink()
    bodies = [HEADER for _ in range(args.files)]
    count = 0
    kernel = 0

    def add(text):
        nonlocal count
        bodies[count % args.files] += text
        count += 1

    for i, third in enumerate(thirds):
        base = f"[row0, row1, {lit(third)}"
        add(f"theorem fourth{i} : step {base}] =\n    {lits(fourths[i])} := by\n  decide +kernel\n\n")
        for j, fourth in enumerate(fourths[i]):
            add(f"theorem fifth{i}_{j} : step {base},\n    {lit(fourth)}] =\n    {lits(fifths[i][j])} := by\n  decide +kernel\n\n")
            for k, fifth in enumerate(fifths[i][j]):
                add(f"theorem case{i}_{j}_{k} : dfs 11 {base},\n    {lit(fourth)},\n    {lit(fifth)}] = false := by\n  decide +kernel\n\n")
                kernel += 1
    names = []
    for k in range(args.files):
        name = "Rows" + chr(ord("A") + k)
        names.append(name)
        (folder / f"{name}.lean").write_text(bodies[k] + FOOTER)
    alls = "module\n\n" + "".join(f"public import Conway99.SixCases.{n}\n" for n in names)
    alls += "\n@[expose] public section\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 4000000\n\nnamespace Conway99\n\nnamespace SixSearch\n\n"
    alls += "theorem step_nil : step [] = [row0] := by decide +kernel\n\n"
    alls += "theorem step_one : step [row0] = [row1] := by decide +kernel\n\n"
    alls += "theorem step_two : step [row0, row1] = thirdRows := by decide +kernel\n\n"
    simpset = "List.any_cons, List.any_nil, List.cons_append, List.nil_append, Bool.or_false"
    for i, third in enumerate(thirds):
        base = f"[row0, row1, {lit(third)}"
        for j, fourth in enumerate(fourths[i]):
            state = f"{base},\n    {lit(fourth)}]"
            alls += f"theorem case{i}_{j} : dfs 12 {state} = false := by\n"
            alls += f"  have h : dfs 12 {state} =\n      ((step {state}).any fun r =>\n        dfs 11 ({state} ++ [r])) := rfl\n"
            alls += f"  rw [h, fifth{i}_{j}]\n"
            if fifths[i][j]:
                lemmas = ", ".join(f"case{i}_{j}_{k}" for k in range(len(fifths[i][j])))
                alls += f"  simp only [{simpset},\n    {lemmas}]\n\n"
            else:
                alls += "  rfl\n\n"
        state = f"{base}]"
        alls += f"theorem case{i} : dfs 13 {state} = false := by\n"
        alls += f"  have h : dfs 13 {state} =\n      ((step {state}).any fun r =>\n        dfs 12 ({state} ++ [r])) := rfl\n"
        alls += f"  rw [h, fourth{i}]\n"
        if fourths[i]:
            lemmas = ", ".join(f"case{i}_{j}" for j in range(len(fourths[i])))
            alls += f"  simp only [{simpset},\n    {lemmas}]\n\n"
        else:
            alls += "  rfl\n\n"
    alls += "theorem third_false : ∀ r ∈ thirdRows, dfs 13 [row0, row1, r] = false := by\n  intro r hr\n"
    alls += "  simp only [thirdRows, List.mem_cons, List.not_mem_nil, or_false] at hr\n"
    alls += "  rcases hr with " + " | ".join(["rfl"] * len(thirds)) + "\n"
    for i in range(len(thirds)):
        alls += f"  · exact case{i}\n"
    alls += "\n" + FOOTER
    (folder / "Rows.lean").write_text(alls)
    print(f"third rows {len(thirds)} fourth rows {len(flat)} fifth rows {kernel} kernel lemmas {count} files {args.files}")


if __name__ == "__main__":
    main()
