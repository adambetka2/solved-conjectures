# Gromov 42. Infinitesimal inversion of metric induction

[Lean sources](lean/Gromov/CurvedNonlinear/) · [Paper (PDF)](docs/gromov_42_inversion.pdf) · [LaTeX source](docs/gromov_42_inversion.tex) · [Hexagon](https://hexagonmath.org/2612.10215v1)

## Statement

[Gromov, Conjecture 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks for infinitesimal invertibility on an open dense set when the target dimension exceeds the number of symmetric tensor components. The [locked statement](../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean) is `Gromov.Curved.Conjecture42`.

Let $n,q$ be natural numbers with $q>s=n(n+1)/2$. Let $M^n,N^q$ be nonempty Hausdorff second-countable smooth manifolds without boundary and $h$ a smooth nondegenerate symmetric covariant two-tensor on $N$, of any signature. There is a strong Whitney open dense set $U\subset C^\infty(M,N)$ and a differential operator $\mathcal R$ of finite order in each argument, smooth in the map jet and linear in the tensor jet, such that for every $f\in U$ and every smooth symmetric covariant two-tensor $g$ on $M$,
```math
V=\mathcal R(f,g)\in\Gamma(f^*TN),\qquad D_f(f\mapsto f^*h)[V]=g .
```

The [case definition](../../partial/gromov-42-curved-targets/lean/Gromov/Curved/SurfaceManifold.lean) fixes $n,q$ and quantifies over both manifolds and the metric. The original conjecture in Lean takes $n>0$. The all-dimensions theorem also covers $n=0$, when the zero operator on all smooth maps suffices. The [Whitney formulation](docs/whitney_inversion.md) allows empty manifolds as well.

## Result

| Lean theorem | Conclusion |
|---|---|
| [`Gromov.Curved.conjecture42`](lean/Gromov/CurvedNonlinear/InfinitesimalInversion.lean) | `Gromov.Curved.Conjecture42` with its original definitions |
| [`Gromov.Curved.infinitesimal_inversion`](lean/Gromov/CurvedNonlinear/AllDimensions.lean) | `Case42 n q` for every $q>s$, including $n=0$ |
| [`Gromov.Curved.whitney_inversion`](lean/Gromov/CurvedNonlinear/WhitneyInversion.lean) | [`Whitney42`](docs/whitney_inversion.md) with Mathlib smooth maps, `IsOpen`, `Dense` and `HasDerivAt`, allowing empty manifolds |
| [`Gromov.CurvedNonlinear.nonlinear42`](lean/Gromov/CurvedNonlinear/InfinitesimalInversion.lean) | Local openness and short-time lifting on a generic set with a differential inverse for $n>0$ |
| [`Gromov.CurvedNonlinear.nonlinear_inversion`](lean/Gromov/CurvedNonlinear/AllDimensions.lean) | [`NonlinearCase42 n q`](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/CasesResult.lean) for every $q>s$, including $n=0$, on nonempty manifolds |
| [`Gromov.Curved.riemannian_prediction`](lean/Gromov/CurvedNonlinear/RiemannianPrediction.lean) | The [2023 prediction](#generic-immersions) with Mathlib's smooth Riemannian metric and $q\ge s+n$ |
| [`Gromov.Curved.generic_immersions`](lean/Gromov/CurvedNonlinear/GenericImmersions.lean) | The same prediction for any smooth pseudo-Riemannian metric. `Case42.immersions` gives the full range $q>s$ |
| [`Gromov.CurvedNonlinear.deformations`](lean/Gromov/CurvedNonlinear/Deformations.lean) | For $q>s$, one generic set supports inversion, immersion, openness, lifting, the bending law and splicing |
| [`Gromov.CurvedNonlinear.euclidean_deformations`](lean/Gromov/CurvedNonlinear/Deformations.lean) and [`microflexibility`](lean/Gromov/CurvedNonlinear/Deformations.lean) | Euclidean specialization for $q>s$, including the infinitesimal assertion in the first item 77 |
| [`Gromov.CurvedNonlinear.sharp_threshold`](lean/Gromov/CurvedNonlinear/Deformations.lean) | For $n>0$ the universal inversion, immersion, nonlinear and joint deformation statements each hold exactly for $q>s$ |
| [`Gromov.Freedom.multiplicity_criterion`](lean/Gromov/CurvedNonlinear/Multiplicity.lean) | Ten Euclidean tests for the universal case or its negation when $n,q>0$, $q\ne s$ and the connected nontrivial source admits an immersion into $\mathbb R^q$ |
| [`Gromov.Curved.graph_realization`](lean/Gromov/CurvedNonlinear/TangentGraph.lean) | For $q>s$, one family of finite-order chart rules gives graphs for every generic base map in the family and every prescribed smooth symmetric tensor |
| [`Gromov.Curved.bundle_realization`](lean/Gromov/CurvedNonlinear/BundleRealization.lean) | For $q>s$ on nonempty manifolds, every smooth symmetric section is the pullback of the [complete lift](#exact-realization-in-the-tangent-bundle) by an immersed graph over any fixed $f$ in the family |

The orders and the rule are chosen before $f,g$. In each chart pair the rule is smooth on an open set containing all relevant map jets. On actual inputs the outputs agree by the tangent transition maps on every overlap. A neighborhood imposes one finite order of jet control on a countable locally finite family of compact chart pieces, with an arbitrary positive tolerance on each piece. This is the [strong Whitney convention](docs/whitney_inversion.md#mapping-space-topology) on noncompact sources. Gromov leaves the topology implicit on p. 42. The distinction matters. On $\mathbb R^n$ with $n>0$ the weak compact-open topology would allow a map into $\mathbb R^q$ to be made constant in a ball outside the controlled compact sets. There its linearization vanishes.

The nonlinear conclusion gives such a $U$ on which metric induction is locally open. It also gives relative short-time lifting of local deformations through solutions for compact Hausdorff parameter spaces. The [definitions](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Statement.lean) specify the support, the common time interval, and preservation of stationary parameters. The general classification question also numbered 42 on [p. 43](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) is separate.

See the [consequences](#consequences) for the precise hypotheses, proofs and links to the statements.

## Relation to earlier work

See the [priority audit](docs/priority.md) for the dated Euclidean results and the scope of the curved-target theorem.

[De Leo, Section 6, Theorem 7](https://archive.intlpress.com/site/pub/files/_fulltext/journals/ajm/2019/0023/0006/AJM-2019-0023-0006-a002.pdf#page=11) treats a class of full second-rank maps to Euclidean space with a dimension condition.

The [existing curved-target library](../../partial/gromov-42-curved-targets/PROOF.md) makes the connection jets part of the coefficient ring. Codimension has to come from the map jets alone, because the target metric is fixed. The argument below proves that condition without a rank hypothesis or any finite generation assumption on the jets of the prescribed connection. The [earlier dimension reduction](../../partial/gromov-42-smooth-targets/PROOF.md) left a range beginning with $(12,79)$. The proof works directly for all $q>s$.

## Proof

For positive source dimension, failure of the universal finite tests at a prime would give a stationary system of adjoint equations of finite rank. A weighted frame and a trace identity then produce a nonzero characteristic direction after specialization. Its ray has involutive ideal, contradicting the exclusion obtained by Taylor contraction. This is the [five-step argument](docs/adjoint_equations.md) for the universal tests. The manifold construction gives the differential right inverse. In dimension zero the inverse has order zero.

## Consequences

Write $`\Phi_h(f)=f^*h`$ and keep the metric $h$ fixed. The [proof of item 42](#proof) gives a differential right inverse of $D\Phi_h$ at generic maps when $q>s$. In $N$, each sufficiently small perturbation of the induced tensor is realized by a nearby map. In the tangent bundle $TN$ with the complete lift metric, we can fix the base map and realize every smooth symmetric two-tensor.

### Generic immersions

In [§3, p. 11 of his 2023 paper](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=13), Gromov predicts that generic immersions are infinitesimally invertible (II) for $q\ge s+n$. The [definition on pp. 1–2](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=3) requires a family of differential right inverses on a smooth neighborhood, with differential dependence on the base map. This is the unnumbered prediction. [Conjecture 3.A](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=14) imposes an additional approximation and curvature problem.

[`Gromov.Curved.riemannian_prediction`](lean/Gromov/CurvedNonlinear/RiemannianPrediction.lean) proves [`RiemannianPrediction`](lean/Gromov/CurvedNonlinear/BundleStatement.lean) with Mathlib's `Bundle.ContMDiffRiemannianMetric`. For each such metric there is one open dense subset $U$ of the full smooth mapping space. Every member is an immersion, and $U$ is open and dense in the subspace of immersions as well. We use the [strong Whitney topology](docs/whitney_inversion.md#mapping-space-topology) throughout.

Before choosing $f\in U$ or the smooth symmetric tensor $g$, choose finite orders $a,b$ and smooth rules $r_{cd}$ on open sets of map jets. In source and target charts $c,d$, write $X$ for the coordinates of $f$. The field $V$ along $f$ has components

$$
V_d(c^{-1}x)=r_{cd}(x,j^aX(x))\big[j^b g_c(x)\big],
\qquad D\Phi_h(f)[V]=g .
$$

Each rule is continuous linear in its tensor argument. The outputs agree on all chart overlaps for actual inputs. [`DerivativeInversion`](lean/Gromov/CurvedNonlinear/WhitneyInversion.lean) uses `HasDerivAt` for the first variation in coordinates along $X+tV$. [`tensorValue_chartTensor`](lean/Gromov/CurvedNonlinear/ChartForms.lean) recovers the original bilinear form at every point from its chart coefficients. [`SmoothSymmetric.chart`](lean/Gromov/CurvedNonlinear/RiemannianPrediction.lean) proves that each smooth symmetric section supplies a valid input.

The step from maps to immersions has a local proof. If $df_x u=0$, evaluating the first variation on $(u,u)$ gives zero for every $V$. By cutting off the square of a coordinate covector one can prescribe a global smooth symmetric tensor taking value $u_i^2$ on $(u,u)$. Surjectivity makes every $u_i$ vanish. The finite-dimensional differential therefore splits, which gives Mathlib's `IsDiffImmersionAt`. See [`Inverts.immersion`](lean/Gromov/CurvedNonlinear/Immersion.lean).

[`Gromov.Curved.generic_immersions`](lean/Gromov/CurvedNonlinear/GenericImmersions.lean) allows a smooth pseudo-Riemannian metric. Applying [`Case42.immersions`](lean/Gromov/CurvedNonlinear/GenericImmersions.lean) to [`infinitesimal_inversion`](lean/Gromov/CurvedNonlinear/AllDimensions.lean) gives the same conclusion for every $q>s$. For $n>0$ this includes $q\ge s+n$. For $n=0$, `zero_source` supplies all dimensions including $q=0$. The immersion statements also handle empty manifolds.

### The universal threshold

[`Gromov.CurvedNonlinear.sharp_threshold`](lean/Gromov/CurvedNonlinear/Deformations.lean) gives four equivalences for every $n>0$. Each of the following [statements](lean/Gromov/CurvedNonlinear/InversionStatements.lean) holds in dimensions $(n,q)$ if and only if $q>s$.

| Lean predicate | Requirement |
|---|---|
| `Case42` | Generic finite-order inversion for every fixed smooth pseudo-Riemannian metric |
| `ImmersionCase` | Inversion on the open dense set of immersions described above |
| `NonlinearCase42` | Inversion, local openness and short relative lifting on a single generic set |
| `DeformationCase` | All the preceding map properties, the dimension law and splicing on a single generic set |

The obstruction uses [Euclidean space](../../../frameworks/methods/lean/Gromov/Unification/Ambient.lean). It gives necessity for the universal assertion and leaves the behavior of individual curved targets at equality undecided. The result gives no explicit bound for the orders $a,b$ over the whole dimension range.

### Deformations and localized bendings

For $q>s$ and nonempty $M,N$, [`Gromov.CurvedNonlinear.deformations`](lean/Gromov/CurvedNonlinear/Deformations.lean) supplies a generic family $U$ with all of the following properties in addition to inversion and immersion.

* **Local openness.** Given $f\in U$ and a neighborhood of $f$, every smooth symmetric tensor sufficiently close to $`f^*h`$ is $`(f')^*h`$ for some $f'$ in that neighborhood and in $U$.
* **Short relative lifting.** Start with a global family in $U$ over a compact Hausdorff parameter space, all inducing the same tensor $g$. Let a local deformation on an open set $O$ start at the restriction of this family and preserve $g$. For each compact $K\subseteq O$, a global deformation matches it near $K$ for a uniform positive time. The global deformation stays in $U$, is unchanged outside a compact subset of $O$ and preserves stationary parameters. See [`CurvedLifts`](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Statement.lean). [Conjecture 21](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16) requires continuation over a full homotopy with changing metric through free maps.
* **Splicing.** For each compact $K$ in an open set $O$, choose an open $W$ and a compact $D$ with $K\subseteq W\subseteq D\subseteq O$. These work for every smooth symmetric $g$. Given a local solution of $D\Phi_h(f)[V]=g$ on $O$ and a global solution with the same right-hand side, there is a global solution agreeing with the first on $W$ and with the second outside $D$. See [`Splice`](../../../frameworks/methods/lean/Gromov/Bendings/Repair.lean).
* **Dimension law.** Fix charts, a point $p$ and a closed set $D$ with $p$ in its interior. For each $k\ge 1$ let $m_k$ be the dimension of the span of arrays of derivatives at $p$ indexed by $0\le\alpha_i< k$, over global smooth fields $V$ along $f$ with $D\Phi_h(f)[V]=0$ and $V=0$ off $D$. Then

$$
\lim_{k\to\infty}\frac{m_k}{k^n}=q-s .
$$

The $k^n$ multi-indices form a rectangular truncation. The [space of arrays](../../partial/gromov-77-multiplicity/lean/Gromov/Freedom/Splitting.lean) uses derivatives of actual global solutions. The [counting proof](../../partial/gromov-77-multiplicity/PROOF.md) uses the finite-order inverse to separate the bending part of a field from the part producing the tensor variation.

### Euclidean specialization and item 77

The first [item 77, p. 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks for infinitesimal invertibility at generic Euclidean immersions and identifies microflexibility as a consequence. For $n>0$, $q>s$ and nonempty $M$, [`Gromov.CurvedNonlinear.microflexibility`](lean/Gromov/CurvedNonlinear/Deformations.lean) proves [`Gromov.Targets.Microflexibility`](../../partial/gromov-77-microflexibility/lean/Gromov/Targets.lean). There is a strong Whitney open dense set of smooth maps $M\to\mathbb R^q$ consisting of immersions. On this set the linearization of metric induction has a differential right inverse of fixed finite orders, smooth in the map jet and linear in the tensor jet. Genericity concerns the space of maps. There is no density claim in each fixed-metric fibre.

To deduce this from item 42, use the Euclidean metric on $\mathbb R^q$ and its global identity chart. The ambient first variation becomes $\langle dX,dV\rangle+\langle dV,dX\rangle$. Restrict the chart rules to the identity chart and transfer the Whitney neighborhoods to Euclidean coordinates. [`euclidean_deformations`](lean/Gromov/CurvedNonlinear/Deformations.lean) gives inversion, local openness, lifting from global initial data, the dimension law and splicing on the same set.

The [independent Euclidean argument](../../partial/gromov-77-microflexibility/PROOF.md) already proves [`Gromov.Lifting.parametric`](../../partial/gromov-77-microflexibility/lean/Gromov/Lifting/Conclusion.lean), also included in the audit. It gives one generic regular class with inversion, local openness and the following [short lifting property](../../partial/gromov-77-microflexibility/lean/Gromov/Lifting/Statement.lean). For open $V\subseteq O$, compact $K\subseteq V$ and any compact parameter space, start with a regular family on $O$ inducing a fixed metric. A local isometric homotopy on $V$ starting from its restriction lifts near $K$ for a uniform positive time. The lift stays regular, preserves stationary parameters and leaves the family unchanged outside a compact subset of $V$.

This gives the lifting in [§3.10, pp. 51–52](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=51) for families of germs represented on common open neighborhoods. No identification of arbitrary continuous families in an abstract inductive limit of germs is used. See the [priority audit](docs/priority.md) for the earlier repository proof and [Hu, Theorem 1.1](https://hexagonmath.org/pdf/2612.05247v2#page=4) for closed sources.

#### Multiplicity away from equality

Assume $n,q>0$, $q\ne s$ and that $M$ is connected, has at least two points and admits an immersion into $\mathbb R^q$. Here a property is typical if it holds on a relatively open dense set of immersions.

[`Gromov.Freedom.multiplicity_criterion`](lean/Gromov/CurvedNonlinear/Multiplicity.lean) removes the old upper bounds on $n$ in [Theorem 4 of the multiplicity proof](../../partial/gromov-77-multiplicity/PROOF.md). Each of the five tests in a row is equivalent to the statement in the first column.

| Universal assertion about item 42 | Equivalent Euclidean tests |
|---|---|
| It holds in dimensions $(n,q)$ | Typical abundance of localized bendings, typical extension of local bendings near compact subsets, isometric path realization of bending germs on a generic class, typical local translation by isometric deformations, typical cubes of pairwise noncongruent realizations |
| It fails in dimensions $(n,q)$ | Typical vanishing of localized bendings, typical kernel rigidity, typical congruence on connected open sets, typical anchoring, typical uniqueness up to rigid motion |

The [joint statements](lean/Gromov/CurvedNonlinear/MultiplicityStatement.lean) give one generic class witnessing all five tests on the applicable side. Above the threshold, the cubes have any prescribed finite dimension and remain inside the class. Each cube agrees with its starting map outside a compact subset of any given nonempty proper open set. Germ paths remain in the class for short time. Slides require an isometric deformation with the prescribed local translation and compact support. The deformation need not stay in the class.

This comparison combines the sharp threshold with the independent Euclidean theorems for items 76 and 77. The critical fibre and the general second question numbered 77 on uniqueness remain separate.

### Exact realization in the tangent bundle

Let $q>s$ and suppose $M,N$ are nonempty. For any smooth nondegenerate symmetric $h$ on $N$, [`Gromov.Curved.bundle_realization`](lean/Gromov/CurvedNonlinear/BundleRealization.lean) gives one smooth nondegenerate symmetric section $h^C$ on $TN$ of signature $(q,q)$ and one nonempty generic set $U$ of base maps. Fix **any** $f\in U$ before choosing $g$. For every smooth symmetric bilinear section $g$ on $M$ there is a smooth immersion $F$ with

```math
F \colon M\longrightarrow TN,\qquad \pi\circ F=f,\qquad F^*h^C=g .
```

This includes degenerate tensors and $g=0$. The projection identity implies that $dF$ is injective because $df$ is injective. The target has dimension $2q$.

#### Calculation

In the coordinates $(y,v)$ induced from $N$ the [complete lift, Hristov p. 78](https://dergipark.org.tr/en/download/article-file/774624#page=1) has matrix

```math
h^C_{(y,v)}=
\begin{pmatrix}
Dh_y[v] & h_y \\
h_y & 0
\end{pmatrix}.
```

Differentiating the change-of-coordinates identity for $h$ gives the transition law for this matrix. On a vector $(u,w)$ put $p=h_yw+\tfrac12 Dh_y[v]u$ in coordinates. The linear map $(u,w)\mapsto(p+u/2,p-u/2)$ takes the pairing to the difference of two Euclidean pairings. Nondegeneracy of $h_y$ makes this map invertible. See [`lifted_transition` and `lifted_signature`](lean/Gromov/CurvedNonlinear/LiftMetric.lean).

Writing $F=(X,Z)$ in a chart gives

```math
\begin{aligned}
(F^*h^C)(u,w)
&= Dh_X[Z]\big(dX\,u,dX\,w\big)\\
&\quad+h_X(dZ\,u,dX\,w)+h_X(dX\,u,dZ\,w)\\
&=D\Phi_h(f)[V]\big(u,w\big),
\end{aligned}
```

where $X,Z$ represent $f,V$. Choosing $V$ by the differential right inverse makes the last expression $g(u,w)$, with no smallness requirement.

The [chart version](lean/Gromov/CurvedNonlinear/LiftStatement.lean) records finite orders and smooth rules fixed before $f,g$. [`graph_realization`](lean/Gromov/CurvedNonlinear/TangentGraph.lean) proves the equality in all chart pairs and with `mfderiv` on Mathlib's tangent spaces. The [section version](lean/Gromov/CurvedNonlinear/BundleStatement.lean) takes arbitrary smooth symmetric sections of continuous bilinear forms and asserts existence of $F$. Each version chooses its own generic set. [`formInChart_lift`](lean/Gromov/CurvedNonlinear/LiftCharts.lean) identifies the coordinate formula with Mathlib's tangent bundle trivializations. [`lift_section`](lean/Gromov/CurvedNonlinear/LiftSection.lean) proves smoothness as a section, symmetry, nondegeneracy and signature.

The construction gives global realizations in $(TN,h^C)$. It makes no claim that arbitrary $g$ can be induced in $(N,h)$, or that the maps are algebraic as required by [Question 39](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=39).

## Reproduction

The repository's full package check is `sh scripts/verify.sh nonlinear`. It checks the original statement audit, reports the axioms of the theorem roots listed in [Audit.lean](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Audit.lean), then replays their export in four kernels.

From a fresh checkout, run `sh scripts/bootstrap.sh MetricInversion +Gromov.CurvedNonlinear`. The [bootstrap script](../../../scripts/bootstrap.sh) prepares the pinned dependencies. With those dependencies installed, `lake build MetricInversion` builds the [theorem files and consequences](lean/Gromov/CurvedNonlinear/). They retain their `Gromov.CurvedNonlinear` module names and import the [shared machinery](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/).

To check the main theorems and use the exact threshold in either direction, run the following from the repository root.

```sh
lake build +Gromov.CurvedNonlinear
lake env lean --stdin <<'LEAN'
import Gromov.CurvedNonlinear
#print Gromov.Curved.Conjecture42
#check (Gromov.Curved.conjecture42 : Gromov.Curved.Conjecture42)
#check (Gromov.Curved.whitney_inversion : Gromov.Curved.Whitney42)
#check (Gromov.Curved.riemannian_prediction : Gromov.Curved.RiemannianPrediction)
#check (Gromov.CurvedNonlinear.sharp_threshold : Gromov.CurvedNonlinear.SharpThreshold)
#check (Gromov.Curved.bundle_realization : Gromov.Curved.BundleRealization)
#print axioms Gromov.Curved.whitney_inversion
#print axioms Gromov.Curved.conjecture42
#print axioms Gromov.Curved.infinitesimal_inversion
#print axioms Gromov.CurvedNonlinear.nonlinear42
#print axioms Gromov.CurvedNonlinear.nonlinear_inversion
#print axioms Gromov.Curved.riemannian_prediction
#print axioms Gromov.Curved.generic_immersions
#print axioms Gromov.CurvedNonlinear.sharp_threshold
#print axioms Gromov.CurvedNonlinear.deformations
#print axioms Gromov.CurvedNonlinear.euclidean_deformations
#print axioms Gromov.CurvedNonlinear.microflexibility
#print axioms Gromov.Lifting.parametric
#print axioms Gromov.Freedom.multiplicity_criterion
#print axioms Gromov.Curved.graph_realization
#print axioms Gromov.Curved.bundle_realization

open Gromov Gromov.Targets Gromov.Curved Gromov.CurvedNonlinear

example {n q : ℕ} (hq : slots n < q) : ImmersionCase n q :=
  (infinitesimal_inversion hq).immersions

example {n q : ℕ} (hn : 0 < n) (hq : q ≤ slots n) : ¬ ImmersionCase n q :=
  fun hi => (Nat.not_lt.mpr hq) ((sharp_threshold n q hn).2.1.mp hi)
LEAN
```

The [statement audit](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/StatementAudit.lean) checks agreement with `ContMDiff`, pullback using `mfderiv`, the first variation and the strong topology. To check that audit and replay only the five original theorem roots, run

```sh
set -eu
src=conjectures/partial/gromov-42-smooth-targets/lean
lake env lean --root="$src" -DwarningAsError=true "$src/Gromov/CurvedNonlinear/StatementAudit.lean"
set -- Gromov.Curved.conjecture42 Gromov.CurvedNonlinear.nonlinear42 \
  Gromov.Curved.infinitesimal_inversion Gromov.CurvedNonlinear.nonlinear_inversion \
  Gromov.Curved.whitney_inversion
work=$(mktemp -d)
lake env "$(lean --print-prefix)/bin/leanexport" Gromov.CurvedNonlinear.WhitneyInversion -- "$@" > "$work/export"
uv run --no-project python -B scripts/audit.py export "$work/export" "$@"
lake check --from-export "$work/export" --paranoid
rm "$work/export"
rmdir "$work"
```

## Verification

The [original statement](../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean) is unchanged. Independent agents compared the statements and definitions to pp. 41–42 without reading the proofs.

The five theorem roots depend only on `propext`, `Classical.choice` and `Quot.sound`. An isolated build compiled `Gromov.CurvedNonlinear.WhitneyInversion` and its 794 local dependencies. The Lean paranoid kernel, con-leche, con-ron and the Lean default kernel accepted the export of these five roots from that build. Both con-leche and con-ron reported 68,564 declarations.

Independent reviewers read the statements and definitions of the consequences without the proofs. They checked the quantifiers for generic immersions, relative lifting, multiplicity and the two formulations of the complete lift against the sources and the definitions cited above.

The full package check (`sh scripts/verify.sh nonlinear`) passed. All 200 theorem roots in [Audit.lean](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Audit.lean), including the 20 statement checks, used only `propext`, `Classical.choice` and `Quot.sound`. The four kernels accepted the combined export. Both con-leche and con-ron reported 79,249 declarations.

A clean checkout rebuilt all 993 local modules using the pinned downstream packages. The two threshold examples and the audit compiled with warnings treated as errors. The fresh export contained all 200 roots and matched the input to the four kernels (SHA-256 `a05a5d85a9ce25a9b56e1f9aefa1cee09e8726d38678fd57e089a8795e10fa88`).

The proof establishes finite orders without giving an explicit numerical bound for the full range.
