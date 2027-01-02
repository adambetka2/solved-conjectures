# Verification of the Mitter conjecture

Checks on 2 January 2027 used the detached source tree based on
`cc652aabd38fa0813ac648aa889d2e97f6a7ffd4` and the local changes described
in [the research record](research.md). The base revision alone contains
only the prior partial work. The [statement hashes and reviews](research.md#statement-review)
identify the two locks. The library remains `WeakMitter`.

## Build and identity of the sources

- Lean `4.38.0-nightly-2026-12-13`, commit `98f26184b4d8308ee0c68a0f6eb1c894cff15e5f`, macOS arm64.
- Downstream `50675b4f6bbce9b2c9e91d8d1f5ab4499a5bced8` with exactly [nightly.patch](../../../../scripts/nightly.patch). The patch affects the two mathlib files in the repository bootstrap.
- The [library root](../lean/WeakMitter.lean) imports all 48 submodules. The prior `Statement.lean`, `Polynomiality.lean`, `DifferentialAlgebra.lean` and `quadratic_obstruction.md` are byte-identical to their versions in the old folder at the base revision.
- The [target registry](../../../../scripts/targets.parquet) adds one row, `mitter`, with 11 theorem names. The other 289 rows have unchanged field values and relative order.

To reproduce from the repository root in a fresh checkout with these changes,
run [the bootstrap](../../../../scripts/bootstrap.sh) and the target build.

```sh
export LEAN_NUM_THREADS=3
export LAKE_CACHE_DIR='' LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=1
sh scripts/bootstrap.sh WeakMitter
lake --no-cache --rehash build WeakMitter
(cd conjectures/solved/mitter-conjecture/lean && find . -name '*.lean' | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256)
```

The digest of the 49 sorted source checksums, including their relative
paths, is `9f9e012072da9f9b0d687152229112ebf6af38a66f40df9f70c8cced2d8fc409`.
For the local clean builds the sources came from a Git archive of the base
revision with this change applied and the tracked files of the pinned
sparse downstream checkout. The downstream diff compared equal to the
bootstrap patch. Neither snapshot contained any `.olean` files at the start.
The first build allowed Lake's cache. The second disabled it with the
variables above and used `lake --no-cache --rehash build WeakMitter`.
Both completed successfully (6,293 jobs). The uncached run took 18 minutes
41 seconds. All 10,563 tracked dependency files matched the pinned sparse
checkout. Lake's traces for 3,085 dependency modules and 49 local modules
were all nonsynthetic. The worktree also passed
`lake --rehash --wfail build WeakMitter`. An independent application of the
local patch to a new archive of the base revision reproduced all changed
files byte for byte.

## Registered roots

[The verification script](../../../../scripts/verify.sh) is invoked with
`sh scripts/verify.sh mitter`. On this host the build, the 11 axiom checks,
the export and Lake's axiom check succeeded. The command as a whole
**exited 1**. The enclosing macOS sandbox prevented `lake check` from
starting each nested sandbox (`sandbox_apply: Operation not permitted`).
The four checker executables below ran directly on the data export in the
existing sandbox and each returned 0. No external submission was made.

To reproduce the separate checks, run the following in a POSIX shell.
The local run used the existing offline `uv` cache for PyArrow.

```sh
set -eu
export LEAN_NUM_THREADS=3 UV_CACHE_DIR="${UV_CACHE_DIR:-$PWD/.lake/uv-cache}"
dir=conjectures/solved/mitter-conjecture/lean/WeakMitter
work=.lake/mitter/replay
mkdir -p "$work"
lake build WeakMitter
uv run --with pyarrow python -B scripts/targets.py audit "$dir" > "$work/commands"
lake env lean -DwarningAsError=true --stdin < "$work/commands" > "$work/axioms"
uv run python -B scripts/audit.py axioms "$work/commands" "$work/axioms"
set -- $(awk '/^#print axioms / { print $3 }' "$work/commands")
bin="$(lean --print-prefix)/bin"
file="$work/mitter.ndjson"
lake env "$bin/leanexport" WeakMitter -- "$@" > "$file"
uv run python -B scripts/audit.py export "$file" "$@"
shasum -a 256 "$file"
"$bin/leanchecker" --from-export "$file"
"$bin/leanchecker-paranoid" --from-export "$file"
"$bin/con-ron" --verified --jobs=3 --progress=20% "$file"
"$bin/con-leche" --verified --jobs=3 --progress=20% "$file"
```

The 11 roots, in the order emitted by the registry, are

| Root in `WeakMitter` | Source |
|---|---|
| `mitter` | [AffineMultipliers](../lean/WeakMitter/AffineMultipliers.lean#L18) |
| `weak_mitter` | [Observation](../lean/WeakMitter/Observation.lean#L120) |
| `mitter_equivalence` | [Reduction](../lean/WeakMitter/Reduction.lean#L97) |
| `Model.affine_of_observations` | [Reduction](../lean/WeakMitter/Reduction.lean#L82) |
| `Model.observation_affine` | [Observation](../lean/WeakMitter/Observation.lean#L99) |
| `Dilation.highest_zero_order` | [HighestOrder](../lean/WeakMitter/HighestOrder.lean#L87) |
| `Dilation.preserved` | [Transverse](../lean/WeakMitter/Transverse.lean#L136) |
| `Model.critical_value` | [Critical](../lean/WeakMitter/Critical.lean#L142) |
| `Dilation.linear_radical` | [LinearRadical](../lean/WeakMitter/LinearRadical.lean#L119) |
| `Dilation.observation_bound` | [Observation](../lean/WeakMitter/Observation.lean#L34) |
| `ocone_quadratic` | [Polynomiality](../lean/WeakMitter/Polynomiality.lean#L855) |

Each printed precisely `[propext, Classical.choice, Quot.sound]`.
[The audit](../../../../scripts/audit.py) also located all 11 in the export.
The following figures include the transitive dependencies.

| Export | Bytes | Declarations | SHA-256 |
|---|---:|---:|---|
| `WeakMitter.mitter` alone | 424,519,311 | 54,630 | `b99fc8d59b1b426a6441113428ee29bfe581dc16356ef9cbe085b59ca895787e` |
| Registered roots | 424,521,143 | 54,632 | `354972abb088a850bcf3e7f88318134b7d73f9dda86826f26b8b490708e77607` |
| All non-internal theorem names under `WeakMitter` | 426,584,251 | 54,808 | `bfbe1d0dbb3a7044f8525035d90fc2b926784d70957121d6b6009088b07216f5` |

The registered exports before the move and from both promoted snapshots
were byte-identical. To reproduce the single-root export, use
`set -- WeakMitter.mitter` in place of the `awk` invocation above, after
checking the registered axioms. The resulting dependency closure includes
`weak_mitter`, `weak_implies_strong`, `Dilation.preserved` and
`Dilation.observation_bound`. It does not need the biconditional
`mitter_equivalence`.

Hashes identify the local files. Different toolchains or export orders
can change them. All three exports were
accepted by `leanchecker`, `leanchecker-paranoid`, `con-ron --verified` and
`con-leche --verified`. The two Lean executables print the same acceptance
message. The other two reported the declaration counts above.

## Extended audit

The following check goes beyond the registered roots. It extracts the
674 non-internal theorem names in the imported namespace, including
generated equations. It checks their dependencies and submits their
joint export to the same four local executables. In this enumeration
Lean warns about four generated `match_1.congr_eq_*` names. The first
attempt treated these warnings as errors. The command below keeps
the warnings visible in the log and audits all the names. The 11
registered roots use warnings as errors and have no such warnings.

The repository's text parser for `#print axioms` treats an apostrophe in
a Lean name as the end of the name. It found 667 of the 674 lines. Seven
auxiliary names end in a prime, for example `WeakMitter.Family.dx'`.
The extended check below matches the closing quote followed by the
literal dependency message, then checks the exact set of names and each
axiom list. The repository verifier is unchanged. Its export checker
recognizes all 674 names.

Of these names, 668 use all three allowed axioms, five use only
`propext`, and one uses `propext` and `Quot.sound`.

```sh
set -eu
export LEAN_NUM_THREADS=3 UV_CACHE_DIR="${UV_CACHE_DIR:-$PWD/.lake/uv-cache}"
work=.lake/mitter/replay
mkdir -p "$work"
lake env lean --stdin > "$work/names" <<'LEAN'
import WeakMitter

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    if `WeakMitter |>.isPrefixOf n then
      if ci.isTheorem && !n.isInternal then names := names.push n
  for n in names.qsort Name.quickLt do
    IO.println n.toString
LEAN
LC_ALL=C sort -u "$work/names" > "$work/sorted"
{ printf 'import WeakMitter\n'; awk '{print "#print axioms "$1}' "$work/sorted"; } > "$work/all.commands"
lake env lean --stdin < "$work/all.commands" > "$work/all.axioms"
uv run python -B - "$work/sorted" "$work/all.axioms" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys
names = Path(sys.argv[1]).read_text().splitlines()
log = Path(sys.argv[2]).read_text()
pairs = re.findall(r"^'(.+)' depends on axioms: \[([^\]\n]*)\]$", log, re.M)
assert len(names) == len(set(names)) == 674
assert sorted(name for name, _ in pairs) == sorted(names)
assert all(set(raw.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for _, raw in pairs)
print(Counter(raw for _, raw in pairs))
PY
set -- $(cat "$work/sorted")
bin="$(lean --print-prefix)/bin"
file="$work/all.ndjson"
lake env "$bin/leanexport" WeakMitter -- "$@" > "$file"
uv run python -B scripts/audit.py export "$file" "$@"
shasum -a 256 "$file"
"$bin/leanchecker" --from-export "$file"
"$bin/leanchecker-paranoid" --from-export "$file"
"$bin/con-ron" --verified --jobs=3 --progress=20% "$file"
"$bin/con-leche" --verified --jobs=3 --progress=20% "$file"
```

## Expanded statement checks

The following input compiled with warnings treated as errors. The first
two examples check the action of the second-order operator and the sign
of the bracket by definitional equality. The third accepts an arbitrary
operator acting by multiplication. Applying it to the constant function
one recovers smoothness of the multiplier, so quantifying over smooth
functions in the statement loses no such operator. The last example
expands the conclusion for all observations.

```sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import WeakMitter

open scoped ContDiff
open WeakMitter

variable (n m : ℕ)
  (f : (Fin n → ℝ) → Fin n → ℝ) (hf : ContDiff ℝ ∞ f)
  (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ ∞ (h j))

example (φ : SmoothFn n) (x : Fin n → ℝ) :
    (zakaiOp f hf h hh φ).val x =
      (1 / 2 : ℝ) * (∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ φ.val y (Pi.single i (1 : ℝ))) x (Pi.single i (1 : ℝ)))
      - (∑ i : Fin n, f x i * fderiv ℝ φ.val x (Pi.single i (1 : ℝ)))
      - (∑ i : Fin n, fderiv ℝ (fun y => f y i) x (Pi.single i (1 : ℝ))) * φ.val x
      - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x)^2) * φ.val x := rfl

example (A B : Module.End ℝ (SmoothFn n)) (φ : SmoothFn n) :
    ⁅A,B⁆ φ = A (B φ) - B (A φ) := rfl

example (E : LieSubalgebra ℝ (Module.End ℝ (SmoothFn n)))
    (hE : E = LieSubalgebra.lieSpan ℝ (Module.End ℝ (SmoothFn n))
      ({zakaiOp f hf h hh} ∪ Set.range (fun j => mulOp (h j) (hh j))))
    (hfin : FiniteDimensional ℝ E)
    (g : (Fin n → ℝ) → ℝ) (P : Module.End ℝ (SmoothFn n))
    (hP : P ∈ E) (hact : ∀ φ : SmoothFn n, ∀ x, (P φ).val x = g x * φ.val x) :
    ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x, g x = (∑ i : Fin n, a i * x i) + b := by
  have he : g = (P (oneFn n)).val := by
    funext x
    rw [hact]
    exact (mul_one _).symm
  have hg : ContDiff ℝ ∞ g := he.symm ▸ mem_smoothFn.mp (P (oneFn n)).property
  have hp : P = mulOp g hg := by
    ext φ x
    exact hact φ x
  subst E
  subst P
  exact mitter n m f hf h hh hfin g hg hP

example (hfin : FiniteDimensional ℝ (estimationAlgebra f hf h hh)) :
    ∀ j, ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x, h j x = (∑ i : Fin n, a i * x i) + b :=
  weak_mitter n m f hf h hh hfin
LEAN
```
