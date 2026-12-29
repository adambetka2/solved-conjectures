# Statement audit against primary source

Every definition and theorem signature in [Quasiconvexity.lean](../lean/MembranePressure/Quasiconvexity.lean), [Statement.lean](../lean/MembranePressure/Statement.lean), [ThermodynamicGap.lean](../lean/MembranePressure/ThermodynamicGap.lean), [KruzikRivaModel.lean](../lean/MembranePressure/KruzikRivaModel.lean), and [IsotropicModel.lean](../lean/MembranePressure/IsotropicModel.lean) was translated back into mathematical prose and checked quantifier-by-quantifier against Kružík–Riva (*J. Nonlinear Sci.* **36**, 37, 2026, pp. 4, 7, 10–11, 15). Note: per explicit session instruction not to invoke subagents, this audit was performed directly against the fetched journal PDF and Lean files.

## 1. Quasiconvexity and envelopes ([Quasiconvexity.lean](../lean/MembranePressure/Quasiconvexity.lean))

- **`Mat32`, `Mat33`, `Vec3`**: $\mathbb{R}^{3\times 2}$, $\mathbb{R}^{3\times 3}$, and Euclidean $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), with Frobenius norm (`Matrix.Norms.Frobenius`) on matrices. Matches Kružík–Riva p. 5 & p. 7 (where $|F|$ is the Euclidean/Frobenius norm on $\mathbb{R}^{3\times 3}$).
- **`unitSquare` and `IsTestMap`**: $Q = (0,1)^2 \subset \mathbb{R}^2$, and $\varphi \in C^1(\mathbb{R}^2; \mathbb{R}^3)$ with compact support $\mathrm{supp}(\varphi) \subseteq (0,1)^2$. `gradMatrix φ x` is the $3\times 2$ Jacobian matrix $[\partial_1 \varphi(x) \mid \partial_2 \varphi(x)]$.
- **`IsQuasiconvex g`**: A real-valued function $g : \mathbb{R}^{3\times 2} \to \mathbb{R}$ is Borel measurable, bounded on every compact set (hence locally bounded), and satisfies Morrey's integral inequality
  $$g(\xi) \le \int_{(0,1)^2} g(\xi + \nabla\varphi(x))\,dx \qquad \forall \xi \in \mathbb{R}^{3\times 2},\; \forall \varphi \in C^1_c((0,1)^2;\mathbb{R}^3).$$
  Section 2 of the [free-membrane paper](membrane_pressure.pdf) explains the test-class equivalence for these real minorants. Smooth stripe tests with constant slopes off a small exceptional set give rank-one convexity by local boundedness. Separate convexity gives continuity, and interior approximation with uniformly bounded gradients then permits Lipschitz tests of zero trace.
- **`quasiconvexEnvelope f ξ`**: $\sup \{ g(\xi) \mid g : \mathbb{R}^{3\times 2} \to \mathbb{R}\text{ quasiconvex},\; g \le f \}$ in `EReal` (`[-∞, +∞]`). For the reduced densities in the paper the envelope is finite, continuous and of polynomial growth by [Anza Hafsa and Mandallena, Section 2.3](https://arxiv.org/pdf/math/0507310). Hence it belongs to the minorant class itself.
- **`quasiconvexCellEnvelope f ξ`**: $\inf_{\varphi \in C^1_c((0,1)^2;\mathbb{R}^3)} \int_{(0,1)^2} f(\xi + \nabla\varphi(x))\,dx$, where `setIntegralEReal` returns the Bochner integral when the integrand is a.e. finite and integrable on the domain and $+\infty$ otherwise. This is a distinct upper bound for singular integrands. For $\operatorname{rank}\xi<2$ the third column cannot give positive determinant on the strip where a compact test vanishes, so this value is infinite. No equality with the minorant envelope is used.
- **Both conventions covered**: Every refutation theorem (`not_kruzikRivaConjecture`, `not_kruzikRivaCellConjecture`, `not_kruzikRivaConjectureFor_kruzikRivaDensity`, `not_kruzikRivaCellConjectureFor_kruzikRivaDensity`, `not_kruzikRivaConjectureFor_isotropicDensity`, `not_kruzikRivaCellConjectureFor_isotropicDensity`, `not_const_shift_of_separable_pos`, `exists_physical_counterexample`) and every minimizer-dependence theorem is proved simultaneously for **both** `quasiconvexEnvelope` and `quasiconvexCellEnvelope`. Because `quasiconvexEnvelope f ≤ quasiconvexCellEnvelope f` (`quasiconvexEnvelope_le_quasiconvexCellEnvelope`) and any intermediate relaxation operator $E$ satisfying Jensen lower bounds from continuous convex minorants and $E f \le f$ is refuted by the same proof (`not_const_shift_of_gap_pos`, `isotropic_not_const_shift_pos`), the disproof does not depend on any technical subtlety between envelope definitions for $+\infty$-valued integrands.

## 2. Membrane hypotheses and conjecture ([Statement.lean](../lean/MembranePressure/Statement.lean))

- **`withThirdCol ξ a`**: the $3\times 3$ matrix $(\xi \mid a)$ with first two columns $\xi$ and third column $a \in \mathbb{R}^3$. Matches Kružík–Riva p. 10.
- **`pressureDensity W π F`**: $W^\pi(F) = W(F) + \pi \det F$ in `EReal` (when $W(F) = +\infty$, $\top + r = \top$ for every $r \in \mathbb{R}$, matching $(-\infty,+\infty]$ arithmetic).
- **`reducedDensity W ξ`**: $W_0(\xi) = \inf_{a \in \mathbb{R}^3} W(\xi \mid a)$ in `EReal`. Matches Kružík–Riva p. 10.
- **`MembraneHypotheses W p c₁ c₂`**:
  - $p > 1$, $c_1 > 0$, $c_2 > 0$;
  - $W : \mathbb{R}^{3\times 3} \to [-\infty,+\infty]$ is continuous (for `EReal` with its order topology, continuity at $\det F_0 \le 0$ means $W(F) \to +\infty$ as $F \to F_0$, matching Kružík–Riva p. 7);
  - $\forall F,\; W(F) = +\infty \iff \det F \le 0$ — exact match to (1.3a);
  - $\forall F,\; c_1 |F|^p - c_2 \le W(F)$ — exact match to (1.3b);
  - $\forall \delta > 0,\; \exists C > 0,\; \forall F,\; \delta \le \det F \implies W(F) \le C(1 + |F|^p)$ — exact match to (1.3c).
- **Additional physical hypotheses verified on the isotropic counterexample**:
  - `FrameIndifferent W`: $\forall R \in SO(3),\; \forall F,\; W(RF) = W(F)$ — exact match to (1.4a).
  - `Isotropic W`: $\forall R, Q \in SO(3),\; \forall F,\; W(RFQ) = W(F)$.
  - `StressFree W`: $(\forall F,\; 0 \le W(F)) \land (\forall F,\; W(F) = 0 \iff F \in SO(3))$ — exact match to (1.4b) together with nonnegativity.
  - `LinearDetControl W c`: $c > 0 \land \forall F,\; |\det F - 1| > 1 \implies c |\det F - 1| \le W(F)$ — exact match to (1.6b).
  - `isotropic_smoothOn_posDet`: $W_{\mathrm{iso},4}$ is $C^\infty$ (`ContDiffOn ℝ ⊤`) on $\{F \in \mathbb{R}^{3\times 3} \mid \det F > 0\}$, strictly stronger than (1.4d) ($C^2$ near $SO(3)$).
- **`KruzikRivaConjectureFor W π` / `KruzikRivaCellConjectureFor W π`**:
  $$\exists c \in \mathbb{R},\; \forall \xi \in \mathbb{R}^{3\times 2},\; \mathcal{Q}(W^\pi)_0(\xi) = \mathcal{Q}W_0(\xi) + c.$$
  The minorant version has the quantifiers of Eq. (2.1) (p. 15) and Eq. (0.1) (p. 4). The compact cell version asks the same question about a different operator.
- **`KruzikRivaConjecture` / `KruzikRivaCellConjecture`**:
  $$\forall W, p, c_1, c_2, \pi,\; \text{MembraneHypotheses}(W,p,c_1,c_2) \to 3 \le p \to (p = 3 \to -c_1 < \pi) \to \text{Eq. (2.1) for }(W,\pi).$$
  Exact quantifier match to Theorem 1.2 (p. 10) + Conjecture (2.1) (p. 15).
- **`membraneEnergy`, `IsGradMembraneMinimizer`, `IsMembraneMinimizer`** (and cell variants):
  - For any measurable planar domain $S \subseteq \mathbb{R}^2$ with $0 < |S| < \infty$, `membraneEnergy W π S y` integrates $\mathcal{Q}(W^\pi)_0(\nabla' y(x'))$ over $S$.
  - `IsGradMembraneMinimizer` quantifies over all matrix fields. A Sobolev weak gradient, extended by zero off the domain, is among those fields. This is the comparison needed for the paper. `IsMembraneMinimizer` uses the pointwise derivative `fderiv` through `gradMatrix`. The derivative agrees with the weak gradient for the affine witnesses. This observation alone would not justify an identification for arbitrary maps.
  - Because `flatEmbedding γ : (x₁, x₂) ↦ (γ x₁, γ x₂, 0)` is linear (hence $C^\infty$ and in $W^{1,p}(S;\mathbb{R}^3)$ for every bounded domain $S$ and every $p \ge 1$), any strict inequality `membraneEnergy W π S (flatEmbedding γ) < membraneEnergy W π S (flatEmbedding 1)` immediately refutes optimality of `flatEmbedding 1` in $W^{1,p}(S;\mathbb{R}^3)$ as well.

## 3. Main theorems verified

- **Separable shift obstruction ([ThermodynamicGap.lean](../lean/MembranePressure/ThermodynamicGap.lean))**. The positive-pressure theorem assumes a strictly increasing attained determinant profile, the two attained scalar minima, lower bounds and differentiability specified in [the proof](../PROOF.md#proof). The negative-pressure lemma reverses the Gibbs gap under different hypotheses. Neither lemma alone asserts dependence of all minimizing sets.
- **Kružík–Riva Section 2.1 model ([KruzikRivaModel.lean](../lean/MembranePressure/KruzikRivaModel.lean))**:
  - `kruzikRiva_membraneHypotheses` verifies (1.3a–c) with $p = 3$, $c_1 = 1/(3\sqrt{3})$, $c_2 = 1$.
  - `kruzikRiva_formal_formula_false` shows $2\sqrt{\pi} < \mathcal{Q}(W^\pi_{\mathrm{KR}})_0(0)$ for all $\pi \ge 0$, pinpointing why the Section 2.1 formal computation underestimates the envelope at $\xi = 0$.
  - `not_kruzikRivaConjectureFor_kruzikRivaDensity` and `not_kruzikRivaCellConjectureFor_kruzikRivaDensity` refute Eq. (2.1) for every $\pi > -1$, $\pi \neq 0$ (strictly covering the entire Theorem 1.2 range $\pi > -c_1 = -1/(3\sqrt{3})$).
  - `not_kruzikRivaConjecture` and `not_kruzikRivaCellConjecture` refute the universally quantified conjecture directly.
  - `kruzikRiva_minimizers_depend_on_pressure` shows that for every $\pi > -1$, $\pi \neq 0$, and every measurable $S \subseteq \mathbb{R}^2$ with $0 < |S| < \infty$, the minimizer sets at pressure $0$ and pressure $\pi$ strictly differ (for both envelopes).
- **Smooth isotropic physical counterexample ([IsotropicModel.lean](../lean/MembranePressure/IsotropicModel.lean))**:
  - `exists_physical_counterexample` witnesses $W_{\mathrm{iso},4}(F) = |F|_F^4/12 + 1/\det F - 7/4$ satisfying `MembraneHypotheses` with $p = 4$ ($> 3$, so no lower bound on $\pi$ is required in Theorem 1.2), `Isotropic`, `FrameIndifferent`, `StressFree`, `LinearDetControl` ($c = 1/8$), and `ContDiffOn ℝ ⊤` on $\det F > 0$ (`isotropic_smoothOn_posDet`), while failing both `KruzikRivaConjectureFor` and `KruzikRivaCellConjectureFor` and exhibiting strictly pressure-dependent minimizers for **every** $\pi \in \mathbb{R} \setminus \{0\}$.
