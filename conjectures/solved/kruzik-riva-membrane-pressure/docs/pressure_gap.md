# Pressure gap and affine competitors

[Statement and scope](../PROOF.md)

The mechanism separating compressible membranes ($\alpha = 0$) from Kirchhoff bending ($`\alpha \in [1,2)`$) is that Kirchhoff bending constrains limiting deformations to be isometries ($\nabla' y^T \nabla' y = I$, freezing the area element $|\partial_1 y \wedge \partial_2 y| = 1$), whereas membranes allow arbitrary in-plane stretch.

1. **Separable thermodynamic pressure-shift gap** ([ThermodynamicGap.lean](../lean/MembranePressure/ThermodynamicGap.lean)). Consider any separable compressible density $W(F) = A(F_1, F_2) + B(F_3) + \Phi(\det F)$ on $\det F > 0$ ($+\infty$ otherwise), where $A : \mathbb{R}^{3\times 2} \to \mathbb{R}$ is continuous and convex, $B \ge 0$ is continuous at $0$ with $B(0) = 0$, and the elastic contribution has a strictly increasing attained determinant profile $e(d) = \min_{\det F = d}(A(F_1,F_2) + B(F_3))$. Define the bulk and pure-volumetric Gibbs minima

   $$
   m(\pi) := \inf_{d>0}\bigl(e(d) + \Phi(d) + \pi d\bigr), \qquad v(\pi) := \inf_{d>0}\bigl(\Phi(d) + \pi d\bigr).
   $$

   For a fixed $\pi>0$ assume that $\Phi$ and $e(d)+\Phi(d)+\pi d$ are bounded below on $d>0$, that $d_0$ and $d_v$ below exist there and that $\Phi$ is differentiable at $d_v$. Comparison of the minimizers $d_0$ of $e + \Phi$ and $d_v$ of $\Phi(d) + \pi d$ (together with Fermat's theorem $\Phi'(d_0) = -\pi < 0$ when $d_0 = d_v$) gives the strict gap

   $$
   m(\pi) - m(0) < v(\pi) - v(0)
   $$

   (`bulkGibbs_sub_lt_volGibbs_sub_of_pos`, with a separate negative-pressure inequality under its own hypotheses in `volGibbs_sub_lt_bulkGibbs_sub_of_neg`). Evaluating at an almost-minimizing bulk matrix $F_0$ bounds any putative constant shift $c$ above by $c \le m(\pi) - m(0) + \varepsilon$. On the other hand, at large flat stretches $\xi_\lambda = \mathop{\mathrm{diag}}(\lambda, \lambda, 0)$ with third column $a_\lambda = (0, 0, d_1/\lambda^2) \to 0$, we have $\det(\xi_\lambda \mid a_\lambda) = d_1$ and $B(a_\lambda) \to 0$, while the continuous convex minorant $A(\zeta) + v(\pi) \le (W^\pi)_0(\zeta)$ passes through quasiconvexification (`le_quasiconvexEnvelope_of_convexOn`) to force $c \ge v(\pi) - v(0) - \varepsilon$. This yields a contradiction for each such $\pi > 0$ (`not_const_shift_of_separable_pos`).

2. **Refutation on Kružík–Riva's Section 2.1 density** ([KruzikRivaModel.lean](../lean/MembranePressure/KruzikRivaModel.lean)). Take the exact $p = 3$ density proposed in Section 2.1 of Kružík–Riva (2026, p. 15):

   $$
   W_{\mathrm{KR}}(F) := \frac{|F_1|^3 + |F_2|^3 + |F_3|^3}{3} + \frac{1}{\det F} \quad (\det F > 0).
   $$

   It satisfies (1.3a)–(1.3c) with $p = 3$, $c_1 = 1/(3\sqrt{3})$, $c_2 = 1$ (`kruzikRiva_membraneHypotheses`) and frame indifference (`kruzikRiva_frameIndifferent`); subtracting $2$ makes it stress-free (`kruzikRivaShifted_stressFree`). By Hadamard's inequality and AM–GM, $W_{\mathrm{KR}}^\pi(F) \ge 2\sqrt{1+\pi}$ for all $F$ and all $\pi > -1$, so $\mathcal{Q}(W_{\mathrm{KR}}^\pi)_0(0) \ge 2\sqrt{1+\pi} > 2\sqrt{\pi}$ for all $\pi \ge 0$ (`kruzikRiva_formal_formula_false`), directly disproving the formal value $2\sqrt{\pi}$ at $\xi = 0$.
   - For $\pi > 0$, `not_const_shift_of_separable_pos` immediately refutes Conjecture (2.1) (`not_kruzikRiva_conjecture_pos`).
   - For $-1 < \pi < 0$, evaluating at $\xi = \mathop{\mathrm{diag}}(\lambda,\lambda,0)$ with $`a = (0,0,\sqrt{-\pi}\,\lambda)`$ gives $`\mathcal{Q}_{\mathrm{cell}}(W^\pi_{\mathrm{KR}})_0(\xi) - \mathcal{Q}(W_{\mathrm{KR}})_0(\xi) \le -\frac{2}{3}(-\pi)^{3/2}\lambda^3 + (\sqrt{-\pi}\lambda^3)^{-1} \to -\infty`$ as $\lambda \to \infty$ (`not_kruzikRiva_conjecture_neg`).
   - For every $\pi > -1$, the homogeneous stretch $\gamma(\pi) = (1+\pi)^{-1/6}$ attains the global lower bound $2\sqrt{1+\pi}$ (`kruzikRiva_scaled_minimizes`). Using the family of convex minorants

     $$
     \frac{1 - u^3}{3}\bigl(|\xi_1|^3 + |\xi_2|^3\bigr) + 2\sqrt{\pi + u^2} \le (W_{\mathrm{KR}}^\pi)_0(\xi) \qquad (u \in (0,1),\; \pi + u^2 \ge 0),
     $$

     we obtain strict energy gaps separating `flatEmbedding 1` and `flatEmbedding γ(π)` for every $\pi > -1$ with $\pi \neq 0$, proving that the minimizers of $\mathcal{E}^\pi_{\mathrm{mem}}$ depend strictly on $\pi$ on every measurable planar domain $S$ with $0 < |S| < \infty$ (`kruzikRiva_minimizers_depend_on_pressure`).

3. **Smooth isotropic $`p = 4`$ physical counterexample** ([IsotropicModel.lean](../lean/MembranePressure/IsotropicModel.lean)). To rule out any strengthening of Conjecture (2.1) with full physical hypotheses (isotropy, $C^\infty$ smoothness, stress-free $SO(3)$ well, $p > 3$ with no lower bound on $\pi$, and linear determinant control (1.6b)), take

   $$
   W_{\mathrm{iso},4}(F) := \frac{|F|_F^4}{12} + \frac{1}{\det F} - \frac{7}{4} \quad (\det F > 0).
   $$

   This density satisfies `MembraneHypotheses` with $p = 4$, $c_1 = 1/12$, $c_2 = 7/4$, is $SO(3)$-bi-invariant (`isotropic_isotropic`), frame-indifferent (`isotropic_frameIndifferent`), $C^\infty$ on $`\{\det F > 0\}`$ (`isotropic_smoothOn_posDet`), stress-free (`isotropic_stressFree`), and linearly determinant-controlled with $c = 1/8$ (`isotropic_linearDetControl`).
   - For every $\pi > 0$, combining an upper bound at $\xi = I_{3\times 2}$ (for $\pi < 4$) or $\xi = \pi^{-1/6} I_{3\times 2}$ (for $\pi \ge 4$) with the large-stretch test $\xi_r = \mathop{\mathrm{diag}}(r^2, r^2, 0)$, $a_r = (0, 0, r^{-3})$ and convex minorant $\frac{1}{12}|\xi|_F^4 + 2\sqrt{\pi} - \frac{7}{4}$ yields a contradiction for every $\pi > 0$.
   - For every $\pi < 0$, the test $\xi = \mathop{\mathrm{diag}}(\lambda,\lambda,0)$, $a = (0,0,-\frac{3}{2}\pi)$ drives $`\mathcal{Q}_{\mathrm{cell}}(W^\pi_{\mathrm{iso},4})_0(\xi) - \mathcal{Q}(W_{\mathrm{iso},4})_0(\xi) \to -\infty`$ as $\lambda \to \infty$.
   - Using the quartic convex minorants $\frac{1-u^3}{12}|\xi|_F^4 + M(u,\pi)$ and exact algebraic factorizations of the degree-7 radial energy polynomials, we prove that for every $\pi > 0$ a compressed flat embedding $\gamma \in (0,1)$ strictly beats the identity (`isotropic_identity_not_minimizer_pos`), while for every $\pi < 0$ a dilated flat embedding $\gamma > 1$ is a global minimizer at pressure $\pi$ that strictly fails to minimize at $\pi = 0$ (`isotropic_scaled_minimizes_neg_not_zero`), yielding `isotropic_minimizers_depend_on_pressure` and the bundled theorem `exists_physical_counterexample` for all $`\pi \in \mathbb{R} \setminus \{0\}`$.
