# Yang–Mills existence and mass gap

The open proposition is [`YangMills.ClayProblem.Problem`](ClayProblem.lean).
A future proof should conclude that proposition without hypotheses. The file
contains no proposed proof of it. It imports only Mathlib and can be moved
with this directory independently of the rest of the repository.

For each compact matrix gauge group with nonabelian simple Lie algebra,
construct a Wilson family with all-order perturbative matching. Find one
continuum refinement of that family whose selected Wightman theory has a
positive finite lower edge above the vacuum. Both the choice of refinement
and the mass can depend on the group. A continuum of energies at the edge
is allowed.

## What to inspect

| Question | Lean declaration |
|---|---|
| Which groups are included? | [GaugeGroup and IsSimple](ClayProblem.lean) |
| What are the vacuum, fields and spectral projections? | [WightmanTheory](ClayProblem.lean) and [Reconstructed](ClayProblem.lean) |
| Which limit has field coverage, stress identities and an OPE? | [ContinuumLimit](ClayProblem.lean) |
| What fixes the perturbative input? | [graphCorrelation](ClayProblem.lean) and [Reference](ClayProblem.lean) |
| What accuracy is required? | [CorrelationExpansion](ClayProblem.lean) and [OPEExpansion](ClayProblem.lean) |
| What ties the limits and the reference together? | [MatchedRefinement and MatchedRun](ClayProblem.lean) |
| What excludes an empty excitation spectrum? | [AtMass and above_edge](ClayProblem.lean) |
| Can a different theory supply the gap? | [Solution and audit](ClayProblem.lean) use the identical selected hierarchy. |

## Scope

[Clay, §§3–4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=5)
gives an informal physical specification. This is a proposed sufficient
version using a particular construction and perturbative scheme. Clay does
not mandate a Wilson lattice, the MS-bar scheme, or matching every selected
refinement. The matrix group convention uses faithful finite-dimensional
unitary presentations. Simplicity is tested on the real Lie algebra. No
abstract representation theorem or equivalence with every possible reading
of Clay is asserted here.

The [public matching challenge](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Challenge.lean)
supplies the existence specification. The 330 source modules reachable from
[its interface](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean)
are included under Apache-2.0. The challenge stub and the construction proof
are excluded. The spectral requirement and the final quantifiers are new.
The [November assessment](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf)
identifies unresolved physical comparisons, including graph normalization,
composite operator mixing and contact terms. Formal type checking cannot
settle those comparisons.

## Check

Use the nested project so Lean selects the upstream toolchain and Mathlib
revision. From the repository root run

```sh
cd yang-mills/statement/clay-statement
lake exe cache get $(awk '/^import Mathlib/ {print $2}' ClayProblem.lean)
lake env lean ClayProblem.lean
```

The last commands in the file report the axioms of the statement and two
consequences. They do not assert the proposition.

### Verification

Lean 4.32.0 with Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` checked [ClayProblem.lean](ClayProblem.lean) with SHA-256
`9d3e126937d83a23f408ab01a9463770e740d00fa3beab0c5335a730ca2b16f9`.
Each of `Problem`, `above_edge` and `audit` reported exactly
`propext`, `Classical.choice` and `Quot.sound`.

The [attribution and modification notice](NOTICE) identifies the upstream work.
The check on 20 December 2026 compared all 330 input modules with their Git blobs before the notice moved to its own file.
