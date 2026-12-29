# Kružík–Riva 2.1. Hydrostatic pressure loads in nonlinear elastic membranes

**Disproof of Kružík–Riva Conjecture (2.1), also numbered (0.1).** The conjecture requires an additive constant in the relaxed density for every admissible material and pressure. Neon's counterexamples also change the free minimizers. For the cubic material of Section 2.1 the comparisons with zero pressure hold for $\pi>-1$, $\pi\ne0$, extending beyond the paper's sufficient lower bound for $p=3$. For the smooth isotropic material with $p=4$ they hold for every nonzero pressure. The general separable theorem below concerns the additive constant under additional hypotheses at positive pressure.

[Kružík & Riva, *Journal of Nonlinear Science* 36, 37 (2026), pp. 4, 7, 10–11, 15–16](https://library.utia.cas.cz/separaty/2026/MTR/kruzik-0648729.pdf) ([DOI 10.1007/s00332-026-10254-y](https://doi.org/10.1007/s00332-026-10254-y) · [arXiv:2504.15864v2](https://arxiv.org/abs/2504.15864)) · [Locked statement](docs/statement.md) · [Definitions](lean/MembranePressure/Statement.lean) · [Source audit](docs/source_audit.md) · [Literature](docs/literature.md)

## Paper results

The Lean declarations below cover the original counterexamples. Both manuscripts contain additional paper proofs without independent refereeing or formal verification. The [literature comparison](docs/literature.md#what-the-papers-add) distinguishes prior results and the remaining claims.

- [Hydrostatic pressure in nonlinear membranes and the Kružík–Riva conjecture (2.1)](docs/membrane_pressure.pdf) · [LaTeX](docs/membrane_pressure.tex). Theorem 1.1 gives a two-gradient disproof. For the cubic material, equation (7) identifies all free minimizers and Theorem 3.1 computes the relaxed energy and the exact range of every pressure difference. At $\pi>0$ the proposed shift $2\sqrt\pi$ is an unattained supremum. The compactly supported cell tests below give infinite energy at deficient rank, where the quasiconvex envelope is finite.
- [Hydrostatic buckling of a clamped composite disk](docs/clamped_pressure.pdf) · [LaTeX](docs/clamped_pressure.tex). Theorem 2.1 derives a joint thin-plate and small-pressure limit. For a disk of radius one with shear modulus one, first Lamé parameter zero inside radius $a$ and $L$ outside, the limiting flat state has a finite positive buckling threshold at $0<\gamma<1$ exactly when $L>4$ and $a^2<(L-4)/(3L)$. Here $\gamma=\lim\varepsilon/(\varepsilon+h^2)$, $h$ is the thickness and $\varepsilon$ is the strain scale. Theorems 5.1 and 6.1 give the relaxed ring and the onset asymptotics in their respective regimes. The onset powers and both dimensionless leading coefficients agree with earlier annular work. Section 6 explains the match and derives the zero trace from an elastic core. At $\gamma=1$ the determined measure includes in-plane deviations. Corollary 2.2 isolates transverse slopes for $\varepsilon=o(h)$. Theorem 7.2 compares the joint limit on displacements with the small-pressure limit of the pointwise reduced densities.

From this directory, rebuild both manuscripts with `latexmk -pdf -cd docs/membrane_pressure.tex docs/clamped_pressure.tex`.

## Statement and scope

Let $W : \mathbb{R}^{3\times 3} \to (-\infty,+\infty]$ be continuous and satisfy hypotheses (1.3a)–(1.3c) of Kružík–Riva (2026, p. 7) with exponent $p \ge 3$ and constants $c_1, c_2 > 0$:

$$
W(F) = +\infty \iff \det F \le 0, \qquad W(F) \ge c_1 |F|^p - c_2,
$$

and for every $\delta > 0$ there exists $C_\delta > 0$ such that $W(F) \le C_\delta(1 + |F|^p)$ whenever $\det F \ge \delta$. Given a constant pressure $\pi \in \mathbb{R}$ (with $\pi > -c_1$ when $p = 3$), put

$$
W^\pi(F) := W(F) + \pi \det F, \qquad (W^\pi)_0(\xi) := \inf_{a \in \mathbb{R}^3} W^\pi(\xi \mid a) \quad (\xi \in \mathbb{R}^{3\times 2}).
$$

Theorem 1.2 of Kružík–Riva (2026, Eq. (1.21)) identifies the $\Gamma$-limit of the rescaled 3D membrane energies as $\mathcal{E}^\pi_{\mathrm{mem}}(y) = \int_S \mathcal{Q}(W^\pi)_0(\nabla' y(x'))\,dx'$, where $\mathcal{Q}$ is the quasiconvex envelope. Conjecture (2.1) (p. 15; Eq. (0.1), p. 4) asserts that there exists a constant $c_\pi \in \mathbb{R}$ such that

$$
\mathcal{Q}(W^\pi)_0(\xi) = \mathcal{Q}W_0(\xi) + c_\pi \qquad \text{for all } \xi \in \mathbb{R}^{3\times 2},
$$

and hence that minimizers of $\mathcal{E}^\pi_{\mathrm{mem}}$ are independent of $\pi$.

In Lean, [Quasiconvexity.lean](lean/MembranePressure/Quasiconvexity.lean) defines Morrey quasiconvexity (`IsQuasiconvex`) on $Q = (0,1)^2$ against $C^1_c(Q; \mathbb{R}^3)$ test maps (`IsTestMap`) and defines two operations.

- `quasiconvexEnvelope f ξ`: $\sup\{ g(\xi) \mid g : \mathbb{R}^{3\times 2} \to \mathbb{R}\text{ quasiconvex},\; g \le f \}$;
- `quasiconvexCellEnvelope f ξ`: $\inf_{\varphi \in C^1_c(Q;\mathbb{R}^3)} \int_Q f(\xi + \nabla\varphi(x))\,dx$.

The first operation agrees here with the quasiconvex envelope used in (1.21). Section 2 of the [membrane paper](docs/membrane_pressure.pdf) justifies the change of test class. The second operation is an auxiliary upper bound. At deficient rank its value is infinite because every compactly supported perturbation leaves an untouched strip. The counterexamples apply to both by separate bounds. The affine optimality argument uses a pointwise lower bound valid for arbitrary gradient fields, including weak gradients.

## Proof

The mechanism separating compressible membranes ($\alpha = 0$) from Kirchhoff bending ($\alpha \in [1,2)$) is that Kirchhoff bending constrains limiting deformations to be isometries ($\nabla' y^T \nabla' y = I$, freezing the area element $|\partial_1 y \wedge \partial_2 y| = 1$), whereas membranes allow arbitrary in-plane stretch.

1. **Separable thermodynamic pressure-shift gap** ([ThermodynamicGap.lean](lean/MembranePressure/ThermodynamicGap.lean)). Consider any separable compressible density $W(F) = A(F_1, F_2) + B(F_3) + \Phi(\det F)$ on $\det F > 0$ ($+\infty$ otherwise), where $A : \mathbb{R}^{3\times 2} \to \mathbb{R}$ is continuous and convex, $B \ge 0$ is continuous at $0$ with $B(0) = 0$, and the elastic contribution has a strictly increasing attained determinant profile $e(d) = \min_{\det F = d}(A(F_1,F_2) + B(F_3))$. Define the bulk and pure-volumetric Gibbs minima

   $$
   m(\pi) := \inf_{d>0}\bigl(e(d) + \Phi(d) + \pi d\bigr), \qquad v(\pi) := \inf_{d>0}\bigl(\Phi(d) + \pi d\bigr).
   $$

   For a fixed $\pi>0$ assume that $\Phi$ and $e(d)+\Phi(d)+\pi d$ are bounded below on $d>0$, that $d_0$ and $d_v$ below exist there and that $\Phi$ is differentiable at $d_v$. Comparison of the minimizers $d_0$ of $e + \Phi$ and $d_v$ of $\Phi(d) + \pi d$ (together with Fermat's theorem $\Phi'(d_0) = -\pi < 0$ when $d_0 = d_v$) gives the strict gap

   $$
   m(\pi) - m(0) < v(\pi) - v(0)
   $$

   (`bulkGibbs_sub_lt_volGibbs_sub_of_pos`, with a separate negative-pressure inequality under its own hypotheses in `volGibbs_sub_lt_bulkGibbs_sub_of_neg`). Evaluating at an almost-minimizing bulk matrix $F_0$ bounds any putative constant shift $c$ above by $c \le m(\pi) - m(0) + \varepsilon$. On the other hand, at large flat stretches $\xi_\lambda = \operatorname{diag}(\lambda, \lambda, 0)$ with third column $a_\lambda = (0, 0, d_1/\lambda^2) \to 0$, we have $\det(\xi_\lambda \mid a_\lambda) = d_1$ and $B(a_\lambda) \to 0$, while the continuous convex minorant $A(\zeta) + v(\pi) \le (W^\pi)_0(\zeta)$ passes through quasiconvexification (`le_quasiconvexEnvelope_of_convexOn`) to force $c \ge v(\pi) - v(0) - \varepsilon$. This yields a contradiction for each such $\pi > 0$ (`not_const_shift_of_separable_pos`).

2. **Refutation on Kružík–Riva's Section 2.1 density** ([KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean)). Take the exact $p = 3$ density proposed in Section 2.1 of Kružík–Riva (2026, p. 15):

   $$
   W_{\mathrm{KR}}(F) := \frac{|F_1|^3 + |F_2|^3 + |F_3|^3}{3} + \frac{1}{\det F} \quad (\det F > 0).
   $$

   It satisfies (1.3a)–(1.3c) with $p = 3$, $c_1 = 1/(3\sqrt{3})$, $c_2 = 1$ (`kruzikRiva_membraneHypotheses`) and frame indifference (`kruzikRiva_frameIndifferent`); subtracting $2$ makes it stress-free (`kruzikRivaShifted_stressFree`). By Hadamard's inequality and AM–GM, $W_{\mathrm{KR}}^\pi(F) \ge 2\sqrt{1+\pi}$ for all $F$ and all $\pi > -1$, so $\mathcal{Q}(W_{\mathrm{KR}}^\pi)_0(0) \ge 2\sqrt{1+\pi} > 2\sqrt{\pi}$ for all $\pi \ge 0$ (`kruzikRiva_formal_formula_false`), directly disproving the formal value $2\sqrt{\pi}$ at $\xi = 0$.
   - For $\pi > 0$, `not_const_shift_of_separable_pos` immediately refutes Conjecture (2.1) (`not_kruzikRiva_conjecture_pos`).
   - For $-1 < \pi < 0$, evaluating at $\xi = \operatorname{diag}(\lambda,\lambda,0)$ with $a = (0,0,\sqrt{-\pi}\,\lambda)$ gives $\mathcal{Q}_{\mathrm{cell}}(W^\pi_{\mathrm{KR}})_0(\xi) - \mathcal{Q}(W_{\mathrm{KR}})_0(\xi) \le -\frac{2}{3}(-\pi)^{3/2}\lambda^3 + (\sqrt{-\pi}\lambda^3)^{-1} \to -\infty$ as $\lambda \to \infty$ (`not_kruzikRiva_conjecture_neg`).
   - For every $\pi > -1$, the homogeneous stretch $\gamma(\pi) = (1+\pi)^{-1/6}$ attains the global lower bound $2\sqrt{1+\pi}$ (`kruzikRiva_scaled_minimizes`). Using the family of convex minorants

     $$
     \frac{1 - u^3}{3}\bigl(|\xi_1|^3 + |\xi_2|^3\bigr) + 2\sqrt{\pi + u^2} \le (W_{\mathrm{KR}}^\pi)_0(\xi) \qquad (u \in (0,1),\; \pi + u^2 \ge 0),
     $$

     we obtain strict energy gaps separating `flatEmbedding 1` and `flatEmbedding γ(π)` for every $\pi > -1$ with $\pi \neq 0$, proving that the minimizers of $\mathcal{E}^\pi_{\mathrm{mem}}$ depend strictly on $\pi$ on every measurable planar domain $S$ with $0 < |S| < \infty$ (`kruzikRiva_minimizers_depend_on_pressure`).

3. **Smooth isotropic $p = 4$ physical counterexample** ([IsotropicModel.lean](lean/MembranePressure/IsotropicModel.lean)). To rule out any strengthening of Conjecture (2.1) with full physical hypotheses (isotropy, $C^\infty$ smoothness, stress-free $SO(3)$ well, $p > 3$ with no lower bound on $\pi$, and linear determinant control (1.6b)), take

   $$
   W_{\mathrm{iso},4}(F) := \frac{|F|_F^4}{12} + \frac{1}{\det F} - \frac{7}{4} \quad (\det F > 0).
   $$

   This density satisfies `MembraneHypotheses` with $p = 4$, $c_1 = 1/12$, $c_2 = 7/4$, is $SO(3)$-bi-invariant (`isotropic_isotropic`), frame-indifferent (`isotropic_frameIndifferent`), $C^\infty$ on $\{\det F > 0\}$ (`isotropic_smoothOn_posDet`), stress-free (`isotropic_stressFree`), and linearly determinant-controlled with $c = 1/8$ (`isotropic_linearDetControl`).
   - For every $\pi > 0$, combining an upper bound at $\xi = I_{3\times 2}$ (for $\pi < 4$) or $\xi = \pi^{-1/6} I_{3\times 2}$ (for $\pi \ge 4$) with the large-stretch test $\xi_r = \operatorname{diag}(r^2, r^2, 0)$, $a_r = (0, 0, r^{-3})$ and convex minorant $\frac{1}{12}|\xi|_F^4 + 2\sqrt{\pi} - \frac{7}{4}$ yields a contradiction for every $\pi > 0$.
   - For every $\pi < 0$, the test $\xi = \operatorname{diag}(\lambda,\lambda,0)$, $a = (0,0,-\frac{3}{2}\pi)$ drives $\mathcal{Q}_{\mathrm{cell}}(W^\pi_{\mathrm{iso},4})_0(\xi) - \mathcal{Q}(W_{\mathrm{iso},4})_0(\xi) \to -\infty$ as $\lambda \to \infty$.
   - Using the quartic convex minorants $\frac{1-u^3}{12}|\xi|_F^4 + M(u,\pi)$ and exact algebraic factorizations of the degree-7 radial energy polynomials, we prove that for every $\pi > 0$ a compressed flat embedding $\gamma \in (0,1)$ strictly beats the identity (`isotropic_identity_not_minimizer_pos`), while for every $\pi < 0$ a dilated flat embedding $\gamma > 1$ is a global minimizer at pressure $\pi$ that strictly fails to minimize at $\pi = 0$ (`isotropic_scaled_minimizes_neg_not_zero`), yielding `isotropic_minimizers_depend_on_pressure` and the bundled theorem `exists_physical_counterexample` for all $\pi \in \mathbb{R} \setminus \{0\}$.

## Lean results

The namespace is `MembranePressure`. All files are imported by the [root module](lean/MembranePressure.lean).

| Theorem | File | Statement |
| --- | --- | --- |
| `integral_gradMatrix_eq_zero` | [Quasiconvexity.lean](lean/MembranePressure/Quasiconvexity.lean) | $\int_{(0,1)^2} \nabla\varphi = 0$ for every $\varphi \in C^1_c((0,1)^2;\mathbb{R}^3)$. |
| `isQuasiconvex_of_convexOn` | [Quasiconvexity.lean](lean/MembranePressure/Quasiconvexity.lean) | Every continuous convex function on $\mathbb{R}^{3\times 2}$ is Morrey quasiconvex. |
| `quasiconvexEnvelope_le_quasiconvexCellEnvelope` | [Quasiconvexity.lean](lean/MembranePressure/Quasiconvexity.lean) | $\mathcal{Q}f(\xi) \le \mathcal{Q}_{\mathrm{cell}}f(\xi)$ for all $f : \mathbb{R}^{3\times 2} \to [-\infty,+\infty]$ and $\xi$. |
| `bulkGibbs_sub_lt_volGibbs_sub_of_pos` | [ThermodynamicGap.lean](lean/MembranePressure/ThermodynamicGap.lean) | $m(\pi) - m(0) < v(\pi) - v(0)$ for $\pi > 0$ under strictly increasing $e$ and smooth $\Phi$. |
| `volGibbs_sub_lt_bulkGibbs_sub_of_neg` | [ThermodynamicGap.lean](lean/MembranePressure/ThermodynamicGap.lean) | $v(\pi) - v(0) < m(\pi) - m(0)$ for $\pi < 0$ if $e$ increases strictly, $m(\pi),v(0)$ are attained, $\Phi$ is differentiable at the chosen minimizer of $v(0)$ and $v(\pi),m(0)$ are finite. |
| `not_const_shift_of_separable_pos` | [ThermodynamicGap.lean](lean/MembranePressure/ThermodynamicGap.lean) | Refutes both `KruzikRivaConjectureFor` and `KruzikRivaCellConjectureFor` for separable compressible densities at $\pi > 0$. |
| `kruzikRiva_membraneHypotheses` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | `MembraneHypotheses kruzikRivaDensity 3 (1 / (3 * Real.sqrt 3)) 1`. |
| `kruzikRiva_formal_formula_false` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | $2\sqrt{\pi} < \mathcal{Q}(W^\pi_{\mathrm{KR}})_0(0)$ for all $\pi \ge 0$. |
| `not_kruzikRivaConjectureFor_kruzikRivaDensity` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | `¬ KruzikRivaConjectureFor kruzikRivaDensity π` for all $\pi > -1$, $\pi \neq 0$. |
| `not_kruzikRivaCellConjectureFor_kruzikRivaDensity` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | `¬ KruzikRivaCellConjectureFor kruzikRivaDensity π` for all $\pi > -1$, $\pi \neq 0$. |
| `not_kruzikRivaConjecture` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | `¬ KruzikRivaConjecture`. |
| `not_kruzikRivaCellConjecture` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | `¬ KruzikRivaCellConjecture`. |
| `kruzikRiva_minimizers_depend_on_pressure` | [KruzikRivaModel.lean](lean/MembranePressure/KruzikRivaModel.lean) | For every $\pi > -1$, $\pi \neq 0$, and measurable $S$ with $0 < |S| < \infty$, minimizers of both membrane energies at $0$ and $\pi$ strictly differ. |
| `isotropic_membraneHypotheses` | [IsotropicModel.lean](lean/MembranePressure/IsotropicModel.lean) | `MembraneHypotheses isotropicDensity 4 (1 / 12) (7 / 4)`. |
| `isotropic_isotropic`, `isotropic_frameIndifferent`, `isotropic_smoothOn_posDet`, `isotropic_stressFree`, `isotropic_linearDetControl` | [IsotropicModel.lean](lean/MembranePressure/IsotropicModel.lean) | Verifies $SO(3)$-bi-invariance, frame indifference, $C^\infty$ smoothness on $\det F > 0$, stress-free $SO(3)$ well, and linear determinant control ($c = 1/8$) for $W_{\mathrm{iso},4}$. |
| `not_kruzikRivaConjectureFor_isotropicDensity`, `not_kruzikRivaCellConjectureFor_isotropicDensity` | [IsotropicModel.lean](lean/MembranePressure/IsotropicModel.lean) | Refutes both envelope forms of Conjecture (2.1) for $W_{\mathrm{iso},4}$ at every $\pi \in \mathbb{R} \setminus \{0\}$. |
| `isotropic_minimizers_depend_on_pressure` | [IsotropicModel.lean](lean/MembranePressure/IsotropicModel.lean) | For every $\pi \in \mathbb{R} \setminus \{0\}$ and measurable $S$ with $0 < |S| < \infty$, minimizers of both membrane energies for $W_{\mathrm{iso},4}$ at $0$ and $\pi$ strictly differ. |
| `exists_physical_counterexample` | [IsotropicModel.lean](lean/MembranePressure/IsotropicModel.lean) | Bundles `MembraneHypotheses` ($p = 4$), `Isotropic`, `FrameIndifferent`, `StressFree`, `LinearDetControl`, failure of both conjectures, and minimizer dependence for all $\pi \neq 0$. |

## Verification

On 29 December 2026, all 40 registered theorem roots in `MembranePressure` compiled cleanly under the pinned toolchain `leanprover/lean4:nightly-2026-12-13` with zero warnings (`-DwarningAsError=true`) and zero `sorry`. Every theorem root reported only the three standard axioms `[propext, Classical.choice, Quot.sound]`, passed `scripts/audit.py axioms`, and produced a 5,590,785-line `leanexport` NDJSON file containing 43,491 declarations. All four bundled external kernels—Lean paranoid (`leanchecker-paranoid`), `con-leche`, `con-ron`, and the default Lean kernel—accepted the export.

Run the following at the repository root with the pinned toolchain:

```sh
sh scripts/bootstrap.sh +MembranePressure
sh scripts/verify.sh kruzik-riva-membrane-pressure
```

(On Linux hosts where `lake check`'s `bwrap` invocation hits `bwrap: Unknown option --cap-drop ALL`, replaying the same `leanexport` file via `lake check --from-export <export> --paranoid --inadvisably-no-sandbox` runs all four kernels directly.)
