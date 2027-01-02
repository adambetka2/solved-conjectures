# Saturated reduction

The [proof for all dimensions](../PROOF.md#proof-in-all-dimensions) covers the higher nullity range beginning at $12\to79$. This calculation concerns the [earlier rescaling argument](lifting_estimates.md#earlier-approach-to-step-12). For a finite coordinate set $I$, field $K$ and valuation subring $V$ with residue field $k$, put
```math
S(A)=\mathop{\mathrm{im}}(A\cap V^I\longrightarrow k^I),\qquad A\subseteq K^I\text{ a linear subspace}.
```
The target is $\dim_k S(A)=\dim_K A$, with strict inclusions preserved and proper relation spaces remaining proper. The approach is to normalize a pivot, eliminate it integrally, and recurse. This is a linear algebra tool, with no novelty claim.

## Relation to the December papers

OpenAI's [December 25 release](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md) develops [synthetic arithmetic cohomology](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L119-L154) from the [synthetic intersection theory](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L398-L475) of the rank argument. It already combines [positive interpolation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L202-L243) with [arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9562-L9585). The [BSD declaration](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean#L9-L20) requires an abelian variety over a number field. None is given by the jet problem.

One transferable idea is [comparing the actual image with its saturation before reduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L14562-L14579). Here the construction uses finite subspaces and [`Conormal.normalize`](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalValuation.lean). It is independent of the arithmetic results. For other applications see [triangle labels](../../../../conway-99/docs/triangle_lifts.md) and [the Wilson trial test](../../../../yang-mills/docs/trial_trace.md).

## What survives

[`SaturatedReduction.lean`](../lean/Gromov/CurvedNonlinear/Remaining/SaturatedReduction.lean) works in `Gromov.CurvedNonlinear.Specialization`. For a nonzero subspace choose an integral vector with pivot 1. Subtracting its multiples realizes the entire reduced pivot kernel by integral vectors whose pivot already vanishes. Rank-nullity and induction give `reduction_rank`. Thus nested spaces of different dimensions remain strictly nested (`reduction_strict`) and a proper space stays proper (`reduction_proper`).

For two subspaces, `reduction_exact` gives
```math
S(A\cap B)=S(A)\cap S(B)\quad\Longleftrightarrow\quad S(A+B)=S(A)+S(B).
```
The excess intersection dimension equals the dimension lost on addition. This is the dimension formula applied before and after reduction.

For the first-order parameter take two copies of the coordinate space, $N(x,y)=(0,x)$ and $D=\ker N$. Write $N_k,D_k$ for their residue versions. If $N(A)=A\cap D$, then `shift_exact` gives
```math
N_k(S(A))=S(A)\cap D_k\quad\Longleftrightarrow\quad S(A+D)=S(A)+D_k.
```
This distinguishes survival of a nonzero quotient from exactness of the first-order action. As a diagnostic example over a discrete valuation ring with uniformizer $t$, take $A$ spanned over the fraction field by $(te_1,e_2)$ and $(0,e_1)$. The shift carries the first to $t$ times the second. Both reduced generators are vertical, so the reduced action is zero on a two-dimensional space. This example is explanatory and has no separate Lean declaration.

The [Taylor limits argument](jet_limits.md) now gives compatible degree truncations and a strict increase over the specialized constant rows for the moving branch. It also gives a sufficient lifting criterion for the first-order action and an example where exactness fails after scaling. Checking the actual stationary symbol remains open.

Build with `lake build +Gromov.CurvedNonlinear.Remaining.SaturatedReduction`.
