# Statement Audit: Clamped Plate and Buckling Eigenvalues on Rectangles and Cuboids

This document translates every definition and theorem statement in `lean/ClampedPlate/Statement.lean` back into mathematical prose, quantifier by quantifier, and verifies equivalence against the primary literature.

## 1. Definitions in `ClampedPlate/Statement.lean`

- **`openBox a`** (line 19):
  For $d \in \mathbb{N}$ and $a : \mathrm{Fin}\,d \to \mathbb{R}$,
  $$\mathrm{openBox}(a) = \prod_{i \in \mathrm{Fin}\,d} \left(-\frac{a_i}{2}, \frac{a_i}{2}\right) \subset \mathbb{R}^d.$$
  For $a_i > 0$, this is the open centered rectangle ($d = 2$) or rectangular cuboid ($d = 3$) of side lengths $a_1, \dots, a_d$, isometric to $\prod_{i=1}^d (0, a_i)$ by translation.

- **`IsTestFun Ω u`** (line 22):
  `ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω`.
  Uses Mathlib's standard definitions of $C^\infty$ smoothness (`ContDiff ℝ ∞`), compact support (`HasCompactSupport`), and topological support (`tsupport`). Equivalently, $u \in C_c^\infty(\Omega)$.

- **`partialDeriv i u x`** (line 25), **`secondPartial i j u x`** (line 28), **`laplacian u x`** (line 31), **`gradSq u x`** (line 34):
  Defined via Mathlib's Fréchet derivative `fderiv ℝ`:
  $$\partial_i u(x) = Du(x)(e_i), \quad \partial_i \partial_j u(x) = \partial_i(\partial_j u)(x), \quad \Delta u(x) = \sum_{i=1}^d \partial_i^2 u(x), \quad |\nabla u(x)|^2 = \sum_{i=1}^d (\partial_i u(x))^2.$$

- **`clampedPlateEigenvalue a`** (line 37):
  $$\Lambda_1(\Omega_a) := \inf \left\{ \frac{\int_{\Omega_a} (\Delta u(x))^2 \, dx}{\int_{\Omega_a} (u(x))^2 \, dx} \;:\; u \in C_c^\infty(\Omega_a),\; \int_{\Omega_a} (u(x))^2 \, dx > 0 \right\}.$$
  Because $H_0^2(\Omega_a)$ is by definition the $H^2(\Omega_a)$-closure of $C_c^\infty(\Omega_a)$, and because $\int_{\Omega_a} (\Delta u)^2 = \int_{\Omega_a} |D^2 u|^2$ on $C_c^\infty(\Omega_a)$ makes both numerator and denominator continuous on $H_0^2(\Omega_a)$, this Rayleigh-quotient infimum agrees identically with the first Dirichlet biharmonic eigenvalue $\inf_{u \in H_0^2(\Omega_a) \setminus \{0\}} \int_{\Omega_a} (\Delta u)^2 / \int_{\Omega_a} u^2$.
  Nonemptiness and boundedness below by $0$ (ensuring `Real.sInf` is a genuine infimum and never returns the empty-set default) are proved in `TrialBound.lean` (`clampedPlateEigenvalue_set_nonempty`, `clampedPlateEigenvalue_set_bddBelow`).

- **`clampedBucklingEigenvalue a`** (line 43):
  $$\Lambda_{\mathrm{buck}}(\Omega_a) := \inf \left\{ \frac{\int_{\Omega_a} (\Delta u(x))^2 \, dx}{\int_{\Omega_a} |\nabla u(x)|^2 \, dx} \;:\; u \in C_c^\infty(\Omega_a),\; \int_{\Omega_a} |\nabla u(x)|^2 \, dx > 0 \right\}.$$
  By density of $C_c^\infty(\Omega_a)$ in $H_0^2(\Omega_a)$ and Poincaré's inequality (so $\int_{\Omega_a} |\nabla u|^2 > 0 \iff u \not\equiv 0$), this agrees identically with the first clamped buckling eigenvalue. Nonemptiness and boundedness below are proved in `TrialBound.lean`.

- **`clampedPlate2D a b`**, **`clampedBuckling2D a b`**, **`clampedPlate3D a b c`** (lines 49–56):
  Specializations to `![a, b]` ($d = 2$) and `![a, b, c]` ($d = 3$).

## 2. Quantifier-by-Quantifier Translation of the Nine Target Theorems

1. **`ClampedPlate2DIsochoricStability`** (`clampedPlate2D_isochoric_stability`, lines 58–62):
   For all real $a > 0$ and $b > 0$:
   $$\Lambda_1(\sqrt{ab}, \sqrt{ab}) + \frac{7}{2}\pi^4\left(\frac{1}{a^4} + \frac{1}{b^4} - \frac{2}{(ab)^2}\right) \le \Lambda_1(a, b).$$
   Check: The square of side $\sqrt{ab}$ has area $ab$; the deficit factor equals $(a^{-2} - b^{-2})^2 \ge 0$, vanishing iff $a = b$.

2. **`ClampedPlate2DIsochoric`** (`clampedPlate2D_isochoric`, lines 64–67):
   For all real $a > 0$ and $b > 0$:
   $$\Lambda_1(\sqrt{ab}, \sqrt{ab}) \le \Lambda_1(a, b) \quad\text{and}\quad \bigl(\Lambda_1(a, b) = \Lambda_1(\sqrt{ab}, \sqrt{ab}) \iff a = b\bigr).$$
   Check: Matches the conjecture of D. Buoso and P. Freitas (*Proc. Amer. Math. Soc.* **148** (2020), 1109–1120; `arXiv:1908.06483`) that the square uniquely minimizes the first Dirichlet biharmonic eigenvalue among all rectangles of fixed area.

3. **`ClampedPlate2DIsoperimetric`** (`clampedPlate2D_isoperimetric`, lines 69–72):
   For all real $a > 0$ and $b > 0$:
   $$\Lambda_1\!\left(\frac{a+b}{2}, \frac{a+b}{2}\right) \le \Lambda_1(a, b) \quad\text{and}\quad \left(\Lambda_1(a, b) = \Lambda_1\!\left(\frac{a+b}{2}, \frac{a+b}{2}\right) \iff a = b\right).$$
   Check: The square of side $(a+b)/2$ has perimeter $4 \cdot (a+b)/2 = 2(a+b)$, equal to the perimeter of the $a \times b$ rectangle.

4. **`ClampedBuckling2DIsochoricStability`** (`clampedBuckling2D_isochoric_stability`, lines 74–78):
   For all real $a > 0$ and $b > 0$:
   $$\Lambda_{\mathrm{buck}}(\sqrt{ab}, \sqrt{ab}) + \frac{1}{12}\pi^2\left(\frac{1}{a^2} + \frac{1}{b^2} - \frac{2}{ab}\right) \le \Lambda_{\mathrm{buck}}(a, b).$$
   Check: The deficit factor equals $(a^{-1} - b^{-1})^2 \ge 0$, vanishing iff $a = b$.

5. **`ClampedBuckling2DIsochoric`** (`clampedBuckling2D_isochoric`, lines 80–83):
   For all real $a > 0$ and $b > 0$:
   $$\Lambda_{\mathrm{buck}}(\sqrt{ab}, \sqrt{ab}) \le \Lambda_{\mathrm{buck}}(a, b) \quad\text{and}\quad \bigl(\Lambda_{\mathrm{buck}}(a, b) = \Lambda_{\mathrm{buck}}(\sqrt{ab}, \sqrt{ab}) \iff a = b\bigr).$$
   Check: Matches the clamped buckling optimality conjecture on rectangles of fixed area.

6. **`ClampedBuckling2DIsoperimetric`** (`clampedBuckling2D_isoperimetric`, lines 85–88):
   For all real $a > 0$ and $b > 0$:
   $$\Lambda_{\mathrm{buck}}\!\left(\frac{a+b}{2}, \frac{a+b}{2}\right) \le \Lambda_{\mathrm{buck}}(a, b) \quad\text{and}\quad \left(\Lambda_{\mathrm{buck}}(a, b) = \Lambda_{\mathrm{buck}}\!\left(\frac{a+b}{2}, \frac{a+b}{2}\right) \iff a = b\right).$$
   Check: Fixed-perimeter square optimality for 2D clamped buckling.

7. **`ClampedPlate3DIsochoricStability`** (`clampedPlate3D_isochoric_stability`, lines 90–95):
   For all real $a > 0$, $b > 0$, $c > 0$, setting $g = (abc)^{1/3}$:
   $$\Lambda_1^{(3)}(g, g, g) + \frac{5}{18}\pi^4\left(\frac{1}{a^4} + \frac{1}{b^4} + \frac{1}{c^4} - \frac{3}{g^4}\right) \le \Lambda_1^{(3)}(a, b, c).$$
   Check: The cube of side $g = (abc)^{1/3}$ has volume $g^3 = abc$. By AM–GM on $a^{-4}, b^{-4}, c^{-4}$, the deficit is nonnegative and vanishes iff $a = b = c$.

8. **`ClampedPlate3DIsochoric`** (`clampedPlate3D_isochoric`, lines 97–101):
   For all real $a > 0$, $b > 0$, $c > 0$, setting $g = (abc)^{1/3}$:
   $$\Lambda_1^{(3)}(g, g, g) \le \Lambda_1^{(3)}(a, b, c) \quad\text{and}\quad \bigl(\Lambda_1^{(3)}(a, b, c) = \Lambda_1^{(3)}(g, g, g) \iff a = b \land b = c\bigr).$$
   Check: Unique volume-constrained minimality of the cube among 3D rectangular cuboids.

9. **`ClampedPlate3DIsoperimetric`** (`clampedPlate3D_isoperimetric`, lines 103–107):
   For all real $a > 0$, $b > 0$, $c > 0$, setting $s = \sqrt{(ab + bc + ca)/3}$:
   $$\Lambda_1^{(3)}(s, s, s) \le \Lambda_1^{(3)}(a, b, c) \quad\text{and}\quad \bigl(\Lambda_1^{(3)}(a, b, c) = \Lambda_1^{(3)}(s, s, s) \iff a = b \land b = c\bigr).$$
   Check: The cube of side $s$ has surface area $6s^2 = 2(ab + bc + ca)$, matching the surface area of the $a \times b \times c$ cuboid.

## 3. Audit Conclusion

No hidden hypotheses, no custom axioms, no weakened regularities, no nonstandard domain or eigenvalue surrogates, and no vacuous `sInf` edge cases exist in `Statement.lean`. Every theorem statement matches its classical PDE formulation exactly.
