# Gromov 3.A. Isometric immersions with controlled curvatures

**Disproof of the statement including subfreedom.** For a fixed compact smooth Riemannian five-manifold $X$, no smooth map $X\to\mathbb R^{20}$ is 5-subfree. This holds even after omitting the pole conditions and the freeness conditions on the hypersurfaces. The map to be approximated is the constant zero map. The target is complete and the obstruction is independent of every curvature coefficient.

[Gromov, *Isometric Immersions with Controlled Curvatures*, JAMR 1 (2023), pp. 11–12, §§3 and 3.A](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=13) · [Locked statement](docs/statement.md) · [Definitions](lean/ControlledCurvature/Statement.lean) · [Source audit](docs/source_audit.md) · [Literature](docs/literature.md)

## Statement and scope

Write $s_m=m(m+1)/2$ and $b_m=\sqrt{3m/(m+2)}$. At $N\ge s_m+1$, §3.A asks to approximate each smooth strictly short map from a compact Riemannian $m$-manifold to a complete Riemannian $N$-manifold by smooth isometric immersions $f_\delta$ at distance at most $\delta$ with

```math
\limsup_{\delta\downarrow 0}\delta\,\mathrm{curv}(f_\delta)
   \le b_m+\Delta(m,N).
```

At $N\ge s_m+m$ the same maps can, according to §3.A, be chosen $m$-subfree. The example uses equality $20=s_5+5$. The local exponential hypersurfaces in §3 are read as embedded germs for the given source metric.

The obstruction leaves open existence of ordinary smooth isometric immersions of this source in this target, and the general approximation problem with subfreedom removed and unspecified low-dimensional error. The second result below concerns the curvature coefficient itself.

## Proof

On $\mathbb R^5$ write coordinates $(x,y,z)$ with $x,y\in\mathbb R^2$. Take
```math
g=|dx|^2+|dy|^2+(dz+y\cdot dx)^2.
```
For $a,b\in\mathbb Z^2$, $c\in\mathbb Z$, put $\sigma=(-1)^{a_1}$. The maps
```math
(x,y,z)\longmapsto (x+a,\ \sigma y+b,\ \sigma z+c-b\cdot x)
```
form a group of affine isometries. Its quotient $X$ is compact and smooth. There is an orientation reversing glide. See [the action](lean/ControlledCurvature/GlideAction.lean), [compactness and separation](lean/ControlledCurvature/CompactQuotient.lean) and [the metric atlas](lean/ControlledCurvature/QuotientAtlas.lean).

1. Lift $f$ to the cover. Form the determinant $D$ of its five first derivatives and fifteen symmetric second derivatives in an adapted frame. Freeness implies $D\ne0$. Under a glide with negative sign, three first-order slots and six second-order slots change sign. Hence $D$ changes sign. See [the determinant](lean/ControlledCurvature/JetOrientation.lean) and [its transformation](lean/ControlledCurvature/JetDescent.lean).
2. Keep only the following [necessary condition](lean/ControlledCurvature/FreeLayers.lean). Depth zero requires freeness. At positive depth, off some local exponential hypersurface centered at the point, all sufficiently near points must have the previous depth. Allow any finite depth at each point. Applied to $D$, the recursion guarantees a point where $D\ne0$, hence both signs.
3. Consider the frontier of the closure of $`\{D>0\}`$. If nonempty, it contains a smooth hypersurface patch which, at every point of the patch, contains an exponential hypersurface germ centered there. The proof uses the two connected sides of a [local slice chart](lean/ControlledCurvature/SliceCoordinates.lean), [the boundary lemma](lean/ControlledCurvature/SignBoundary.lean) and [induction on depth](lean/ControlledCurvature/SubfreeBoundary.lean).
4. The metric $g$ admits no such patch. Horizontal geodesics have explicit quadratic central coordinate. Comparing them at displaced centers first forces the tangent planes to be horizontal, then contradicts the nonzero skew form of the horizontal distribution. See [the calculation](docs/geometric_obstruction.md) and [the local contradiction](lean/ControlledCurvature/ContactHypersurfaces.lean).

Thus no such map exists. The positive definite source metric makes the constant map strictly short. Even one required approximant would contradict step 4.

## Lean results

The namespace is `Gromov.Controlled`.

| Theorem | Statement |
| --- | --- |
| [§3.A counterexample](lean/ControlledCurvature/Counterexample.lean) | `counterexample (C : ℝ) : ¬ Case3A 5 20 C` |
| [All profiles](lean/ControlledCurvature/Counterexample.lean) | `not_conjecture (Δ : ℕ → ℕ → ℝ) : ¬ Conjecture3A Δ` |
| [Fixed data](lean/ControlledCurvature/Counterexample.lean) | `Obstruction.no_free_layers` rules out the weakened recursion for every smooth map on $X$. `Obstruction.no_approximation` excludes every coefficient on the same data. |
| [Profile variants](lean/ControlledCurvature/Counterexample.lean) | `no_numerical_statement` and `no_limiting_statement` exclude even numerical and limiting formulations with the subfree requirement. [`no_joint_statement`](lean/ControlledCurvature/Transfer.lean) also follows independently from the failure of exact closed attainment. |
| [Metric inversion](lean/ControlledCurvature/Inversion.lean) | `inversion_without_subfreedom` gives a generic set with differential right inverses, local openness and lifting on this same source and target. Every member fails the necessary condition for the fixed source metric. |
| [Sequence and radius](lean/ControlledCurvature/ReciprocalRadii.lean) | `family_iff_reciprocal` equates the all-radii bound and a sequence at $1/i$ with coefficient $Ci+o(i)$, for an arbitrary extra map predicate. |
| [Flat torus lower bound](lean/ControlledCurvature/TorusBound.lean) | `flat_torus_bound` gives $\sqrt 2\le\delta K$ for an isometric square flat two-torus in the radius $\delta$ ball of $\mathbb R^4$ with curvature bounded by $K$. |
| [Sharp coefficient](lean/ControlledCurvature/ProductCircles.lean) | `flat_torus_iff` gives `Approximation (angular 2) (standard 4) (fun _ => 0) C ↔ Real.sqrt 2 ≤ C`. |
| [Clifford threshold](lean/ControlledCurvature/Transfer.lean) | `four_bound_iff` gives `CliffordBound 2 4 C ↔ Real.sqrt (3/2) < C`. |
| [Geometric interpretation](lean/ControlledCurvature/CliffordModel.lean) | `clifford_model` identifies the integer inequality with the explicit equal-radius torus model. `geometric_separation` separates the two bounds for every $\sqrt{3/2}< C<\sqrt 2$. |
| [Exact attainment](lean/ControlledCurvature/CliffordPlanes.lean) | `prime_obstruction` excludes `CliffordBound 2 q (baseline 2)` at every prime $q>3$. `no_section_two_a` excludes the exact closed-subtorus reading of §2.A by taking $q=53$. |

The separate [coefficient calculation](docs/curvature_bounds.md) explains why allowing a positive error or a nonclosed immersed plane changes the last conclusion. At $(m,N)=(2,4)$ subfreedom is absent. Any valid general curvature bound there must have $\Delta(2,4)\ge\sqrt 2-\sqrt{3/2}$.

## Relation to Gromov 42

[Theorem 42](../gromov-42-infinitesimal-inversion/lean/Gromov/CurvedNonlinear/InfinitesimalInversion.lean) supplies the generic set. [The window estimate](lean/ControlledCurvature/MetricWindows.lean) converts jet proximity to distance control. For every $\delta>0$ a generic map $f$ is within $\delta/2$ of zero. Every smooth symmetric tensor in a suitable window about $`f^*h`$ is the pullback by a generic map within $\delta$ of zero. For positive definite tensors these maps are immersions. The window depends on $f$ and $\delta$. There is no conclusion that the prescribed $g$ belongs to that window. The geometric proof uses the [metric and jet definitions](../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean), the [pullback](../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Statement.lean) and [Riemannian tensors](../../partial/gromov-local-embeddings/lean/Gromov/LocalDecomp/Decomp75.lean).

## Verification

On 28 December 2026 the full check of all 28 theorem roots reported only the three standard axioms. The Lean paranoid, con-leche, con-ron and default Lean kernels accepted the export. The pinned toolchain is `leanprover/lean4:nightly-2026-12-13`.

Run the following at the repository root with the pinned toolchain.

```sh
sh scripts/bootstrap.sh +ControlledCurvature
sh scripts/verify.sh gromov-3a
```

The second command generates the 28 theorem checks from the registry, runs `#print axioms`, restricts the allowed dependencies to `propext`, `Classical.choice` and `Quot.sound`, exports the requested roots and replays the export with `lake check --from-export … --paranoid`. The [root module](lean/ControlledCurvature.lean) imports all proof files.
