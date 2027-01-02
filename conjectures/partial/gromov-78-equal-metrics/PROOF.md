# Maps with equal induced metrics

[Gromov, question 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks for approximation of continuous tuples by $C^r$ maps inducing equal metrics. For equality of pullback tensors the threshold is sharp. For positive definite pullbacks there are sufficient and excluded ranges. The classification is incomplete. An obstruction on one compact cube also rules out universal approximation with a prescribed positive continuous error on the whole manifold.

**Maps allowing a degenerate common tensor.** Fix $n,q\ge 1$, $k\ge 2$, and a positive integer $r$ or $r=\infty$. On every nonempty Hausdorff second-countable smooth boundaryless $n$-manifold the following approximation property holds exactly when $q\ge n$. Given continuous $f_1,\ldots,f_k$ into $\mathbb R^q$, a compact subset $K$ and $\varepsilon>0$, there exist global $C^r$ maps $g_a$ with identical Euclidean pullbacks everywhere and $`\|g_a-f_a\|<\varepsilon`$ on $K$. Here “on every” is inside the equivalence. The obstruction uses $\mathbb R^n$. See [the statement and source notes](docs/equal_pullbacks.md) and [the Lean proof](lean/Gromov/EqualMetrics/MapThreshold.lean).

**Immersions in the range $`q\ge 2n`$.** For the same manifolds and any positive finite number of maps, including one, $q\ge 2n$ suffices for global smooth immersions with the same positive definite pullback and the same approximation requirement. The proof uses the [immersion statement](docs/common_immersions.md) and its [Lean implementation](lean/Gromov/EqualMetrics/ImmersionRange.lean). This leaves $n< q<2n$ outside this sufficient range.

**Fine approximation.** Both conclusions above hold with $`\|g_a(x)-f_a(x)\|_\infty<\varepsilon(x)`$ at every $x\in M$ for any continuous $\varepsilon:M\to(0,\infty)$. This allows unbounded data and errors tending to zero at infinity. See [the precise statements](docs/fine_approximation.md) and [the Lean proof](lean/Gromov/EqualMetrics/FineThreshold.lean).

**Codimension one, positive definite case.** For every $n\ge3$ some $\varepsilon>0$ rules out simultaneous uniform approximation of $x\mapsto(x,0)$ and $x\mapsto 0$ on $[-1,1]^n$ by global $C^2$ immersions $F,G:\mathbb R^n\to\mathbb R^{n+1}$ with equal induced metrics. The second version uses the smooth pair predicate requiring injectivity of the combined differential. See [the targets](lean/Gromov/EqualMetrics/NormalTarget.lean) and [the proof](lean/Gromov/EqualMetrics/Hypersurface.lean) (`Gromov.EqualMetrics.Normal.hypersurface`, `Gromov.EqualMetrics.Normal.smooth_obstruction`).

Consequently universal approximation by immersions fails for $n\ge3$, $q=n+1$, every finite $k\ge2$ and $r=2,3,\ldots,\infty$. Use the inclusion as the first entry and zero for the others. See [the tuple statement](lean/Gromov/EqualMetrics/TupleTarget.lean) and [the proof](lean/Gromov/EqualMetrics/TupleObstruction.lean) (`Gromov.EqualMetrics.Normal.tuple_obstruction`). Gromov uses the word maps, so the positive definite requirement matters.

**Higher codimension.** Write $q=n+p$. If $n>p(p+2)$, universal smooth approximation by equal-metric immersions fails for every $k\ge2$. On the closed unit cube, the first $n$ coordinates of $F$ cannot approximate the identity arbitrarily well while $G$ approximates zero. The other coordinates of $F$ are unrestricted. See [the statements](lean/Gromov/EqualMetrics/RadicalTarget.lean), [the cube proof](lean/Gromov/EqualMetrics/RadicalGraph.lean) and [the tuple proof](lean/Gromov/EqualMetrics/RadicalTuples.lean) (`radical_exclusion` and `radical_tuples` in `Gromov.EqualMetrics.Normal`).

**Surface test.** At $(n,q)=(2,3)$ any such smooth pair within the tolerance of [`surface_curvature`](lean/Gromov/EqualMetrics/SurfaceCurvature.lean) must have a point inside the square where the Gauss map of $G$ has rank two. For every $0\le p< n$, the same approximation problem fails under either of two extra restrictions. [`piece_exclusion`](lean/Gromov/EqualMetrics/RigidPieces.lean) treats $C^1$ pairs related pointwise by a finite list of rigid motions. [`jet_exclusion`](lean/Gromov/EqualMetrics/JetAgreement.lean) treats smooth equal-metric pairs whose first and second derivatives match under one orthogonal map at each point, allowed to vary with the point.

**Remaining smooth cases.** The unrestricted positive definite problem remains open here for $(n,q)=(2,3)$ and for $p\ge2$ with $p< n\le p(p+2)$. The higher-codimension proof uses smoothness. It does not settle the corresponding finite regularity questions.

Write $s_n=n(n+1)/2$ and $T^n=\mathbb R^n/\mathbb Z^n$. A pair $(f_1,f_2)$ has equal metrics if and only if the map $(f_1,f_2)\colon M\to\mathbb R^{q,q}$ is isotropic for the split form $|y_1|^2-|y_2|^2$.

**Theorem 1 (above $`s_n`$).** Let $n\ge1$, $q>s_n$ and $m\ge1$. For continuous $f_1,\dots,f_m\colon\mathbb R^n\to\mathbb R^q$, a compact $K\subset\mathbb R^n$ and $\varepsilon>0$, there are smooth immersions $g_1,\dots,g_m\colon\mathbb R^n\to\mathbb R^q$ that all induce the same metric on $\mathbb R^n$ and satisfy $|g_a-f_a|<\varepsilon$ on $K$. If the $f_a$ are $\mathbb Z^n$-periodic, the $g_a$ can be chosen $\mathbb Z^n$-periodic and $\varepsilon$-close everywhere, which gives the statement on $T^n$.

**Theorem 2 ($`q=n`$).** Let $M$ be a connected Hausdorff smooth $n$-manifold with more than one point. If $f_1,f_2\colon M\to\mathbb R^n$ are smooth, induce equal metrics, and $(f_1,f_2)$ is an immersion, then $f_2=Of_1+c$ with $O$ orthogonal. Hence there are continuous $f_1,f_2$, a compact $K$ and $\varepsilon>0$ admitting no such approximation.

**Theorem 3 (dimension one without immersion).** For $n=q=1$, smooth $m$-tuples with $|f_1'|=\dots=|f_m'|$ are $C^0$-dense on compact subsets of $\mathbb R$ and among $1$-periodic functions.

**Theorem 4 (rigidity below $`s_n`$).** Let $q< s_n$ and $M$ connected. For a generic smooth $f_1\colon M\to\mathbb R^q$, every smooth $f_2$ with the same induced metric is $Of_1+c$ with $O$ orthogonal.

**Theorem 5 (isotropic maps).** If $q_++q_-\le s_n+n$, no isotropic immersion of an open set of $\mathbb R^n$ into $\mathbb R^{q_+,q_-}$ admits a prolonged differential right inverse of the linearized metric operator. In particular equal-metric pairs are never infinitesimally invertible when $s_n<2q\le s_n+n$. At $(n,q_+,q_-)=(2,3,3)$, just above the band, there is an isotropic immersion with an explicit first-order smooth right inverse.

**Theorem 6 (regular locus and open manifolds).** Let $q_++q_->s_n$. There is an open jet relation $\Omega$, invariant under diffeomorphisms of the source, whose holonomic sections into $\mathbb R^{q_+,q_-}$ form an open dense set of immersions of every manifold $M^n$, with short parametric homotopy lifting for the metric equation. Given a smooth family of local $\Omega$-regular solutions around the cube $`[0,1]^{n-1}\times\{0\}`$, there is a global $\Omega$-regular solution on $\mathbb R^n$ for the zero metric, and on the open slab $(0,1)^{n-1}\times\mathbb R$ for metrics pulled back from $\mathbb R^{n-1}$; this is the open-manifold argument of [Gromov, pp. 52–53](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=52).

Theorem 4 alone does not exclude approximation in the immersion question.

## Proof

### Codimension one

The [normal field argument](docs/equal_metrics.md#codimension-one) treats the positive definite obstruction. See also the [higher codimension and surface arguments](docs/equal_metrics.md#higher-codimension-and-surfaces).

The [constructions](docs/equal_metrics.md#maps-allowing-a-degenerate-common-tensor) distinguish maps with a possibly degenerate common tensor from immersions. The [fine approximation argument](docs/equal_metrics.md#fine-approximation-on-noncompact-manifolds) covers noncompact sources. The [proofs of Theorems 1–6](docs/equal_metrics.md#theorem-1) give the additional hypotheses in each range.

## Lean

| File | Content |
|---|---|
| [EqualMetrics.lean](lean/Gromov/EqualMetrics.lean) | Library root |
| [Statement.lean](lean/Gromov/EqualMetrics/Statement.lean) | Original statements |
| [PlaneTarget.lean](lean/Gromov/EqualMetrics/PlaneTarget.lean) | Smooth classification target, cube test and finite motions |
| [RadicalTarget.lean](lean/Gromov/EqualMetrics/RadicalTarget.lean) | Higher codimension and pointwise jet agreement |
| [SurfaceTarget.lean](lean/Gromov/EqualMetrics/SurfaceTarget.lean) | Necessary rank of the surface Gauss map |
| [PlaneAudit.lean](lean/Gromov/EqualMetrics/PlaneAudit.lean) | Axiom checks for the new obstructions |
| [CommonMaps.lean](lean/Gromov/EqualMetrics/CommonMaps.lean) | Universal map and pair statements |
| [MapThreshold.lean](lean/Gromov/EqualMetrics/MapThreshold.lean) | Both equivalences |
| [MapAudit.lean](lean/Gromov/EqualMetrics/MapAudit.lean) | Expanded statements and axiom checks |
| [CommonImmersions.lean](lean/Gromov/EqualMetrics/CommonImmersions.lean) | Smooth immersion targets |
| [ImmersionRange.lean](lean/Gromov/EqualMetrics/ImmersionRange.lean) | Sufficient range for tuples and pairs |
| [ImmersionAudit.lean](lean/Gromov/EqualMetrics/ImmersionAudit.lean) | Expanded immersion statements and axiom checks |
| [FineMaps.lean](lean/Gromov/EqualMetrics/FineMaps.lean) | Pointwise approximation targets |
| [FineThreshold.lean](lean/Gromov/EqualMetrics/FineThreshold.lean) | Fine approximation for tuples of maps and immersions |
| [FineAudit.lean](lean/Gromov/EqualMetrics/FineAudit.lean) | Expanded fine statements and axiom checks |
| [DiffInvariant.lean](lean/Gromov/EqualMetrics/DiffInvariant.lean) | Invariant regular locus |
| [Hprinciple.lean](lean/Gromov/EqualMetrics/Hprinciple.lean) | Approximation near cubes and open manifolds |
| [Obstruction.lean](lean/Gromov/EqualMetrics/Obstruction.lean) | Isotropic band, the $(2,3,3)$ witness, $q=n$ and rigidity below $s_n$ |
| [Gromov78.lean](lean/Gromov/EqualMetrics/Gromov78.lean) | Pairs above $s_n$, on the torus and in dimension one |
| [Gromov78Tuples.lean](lean/Gromov/EqualMetrics/Gromov78Tuples.lean) | Tuples above $s_n$ and in dimension one |
| [StatementAudit.lean](lean/StatementAudit.lean) | Checks of the statements |

## Pairs of surfaces in three dimensions

The case of two immersions with a common positive definite metric in dimension two and codimension one remains open here. [`immersion_pair_of_fst`](lean/Gromov/EqualMetrics/SurfacePairs.lean) proves that the paired map is an immersion when the first map is an immersion and the second is smooth. It imposes no equality of induced metrics. [`Hw_sign_change`](lean/Gromov/EqualMetrics/ThetaSurface.lean) gives opposite signs for two derivatives in the theta-function construction. [`psingW_tame_bound`](lean/Gromov/EqualMetrics/TameFlow.lean) bounds the auxiliary flow term under its smoothness and size hypotheses.

Run `lake build Gromov.EqualMetrics`.

The [characteristic-flow estimates](https://github.com/adambetka2/solved-conjectures/blob/3d1d2e6e22779e0af6d6de186e83fe712909ee3e/conjectures/partial/gromov-78-equal-metrics/lean/Gromov/EqualMetrics/CharFlow.lean) and [periodic reduction](https://github.com/adambetka2/solved-conjectures/blob/3d1d2e6e22779e0af6d6de186e83fe712909ee3e/conjectures/partial/gromov-78-equal-metrics/lean/Gromov/EqualMetrics/PeriodicPseudo.lean) are uncompiled drafts. The results above do not depend on them.
