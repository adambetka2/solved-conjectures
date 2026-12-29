# Blackstone–Miller–Mitchell Conjectures 9 & 10. Pearcey integral and the nonlocal Benjamin–Ono string equation

**Unconditional resolution of Conjectures 9 and 10.** For every $T \in \mathbb{R}$, the Pearcey integral $\tau(T, Z)$ has no zeros in the closed upper half-plane $\{Z \in \mathbb{C} : \operatorname{Im} Z \ge 0\}$ and in particular never vanishes on $\mathbb{R}^2$. Consequently, the universal critical-point profile $U(T, X) = -2\,\operatorname{Im}(\partial_X \log \tau(T, X))$ is globally real-analytic on $\mathbb{R}^2$, both singular integrals $|D_X|U$ and $|D_X|(U^2)$ converge as Cauchy principal values with Lebesgue-integrable tails, and $U$ is a global solution of both the nonlocal Benjamin–Ono string equation of Masoero–Raimondo–Antunes and the Benjamin–Ono PDE.

[Blackstone–Miller–Mitchell, *Commun. Math. Phys.* **407** (2026), no. 3, Paper No. 60](https://doi.org/10.1007/s00220-025-05506-z) ([`arXiv:2410.21581`](https://arxiv.org/abs/2410.21581)) · [Masoero–Raimondo–Antunes, *Physica D* **292–293** (2015), 1–7](https://doi.org/10.1016/j.physd.2014.09.007) ([`arXiv:1312.3880`](https://arxiv.org/abs/1312.3880)) · [Root module](lean/PearceyString.lean) · [Main theorems](lean/PearceyString/StringEquation.lean)

## Statement and scope

The Benjamin–Ono equation
$$
\partial_t u + \partial_x (u^2) = \epsilon\,\partial_x |D_x| u, \qquad |D_x| f(x) := -\frac{1}{\pi}\,\mathrm{P.V.}\int_{\mathbb{R}} \frac{f'(y)\,dy}{y - x},
$$
models one-dimensional internal gravity waves on the pycnocline of a deep stratified two-layer fluid ([Blackstone–Gassot–Gérard–Miller, *Séminaire Laurent Schwartz* (2023–2024), Exp. No. VI](https://doi.org/10.5802/slsedp.169)). Near a generic gradient catastrophe in the small-dispersion limit $\epsilon \downarrow 0$, Blackstone, Miller, and Mitchell (*CMP* **407**, 2026, eqs. (51)–(52)) define the entire Pearcey integral
$$
\tau(T, Z) := \int_{\infty e^{-7i\pi/8}}^{\infty e^{-3i\pi/8}} e^{i(\zeta^4 - T\zeta^2 - Z\zeta)}\,d\zeta, \qquad (T, Z) \in \mathbb{C}^2,
$$
and the real-valued universal profile
$$
U(T, X) := -2\,\operatorname{Im}\!\left(\frac{\partial_X \tau(T, X)}{\tau(T, X)}\right), \qquad (T, X) \in \mathbb{R}^2.
$$
They formulate two conjectures (Conjectures 9 and 10, eq. (60)):

1. **Conjecture 9 (real nonvanishing).** $\tau(T, X) \neq 0$ for all $(T, X) \in \mathbb{R}^2$.
2. **Conjecture 10 (nonlocal Benjamin–Ono string equation).** Assuming Conjecture 9, $U(T, X)$ is a global solution of the Masoero–Raimondo–Antunes nonlocal ODE
   $$
   X - 2 U T + 4 U^3 - 6 U |D_X| U - 3 |D_X|(U^2) - 4 \partial_X^2 U = 0
   $$
   for all $(T, X) \in \mathbb{R}^2$.

Note on priority: the survey [Gassot–Gérard–Miller (`arXiv:2610.00770`, Sept 2026, §3.3.1, eqs. (72)–(73))](https://arxiv.org/abs/2610.00770) cites an in-preparation manuscript of Z. Cheng (2026) for the real-axis nonvanishing $\tau(T, X) \neq 0$ (Conjecture 9); the stronger closed upper half-plane nonvanishing proved here and the nonlocal string equation (Conjecture 10) are proved unconditionally and machine-checked in Lean 4 below.

## Proof

The proof separates into two general analytic methods—one for upper-half-plane zero-freeness of third-order Pearcey-type ODEs, and one for converting nonlocal Hilbert-derivative equations into local complex ODEs—combined with uniform steepest-descent estimates for $\tau(T, Z)$ across $\overline{\mathbb{C}}_+$.

1. **Linear ODE, contour shift, and right-half-line decay ([`PearceyIntegral.lean`](lean/PearceyString/PearceyIntegral.lean)).** Parametrizing $\tau(T, Z)$ along the two rays $\zeta = r e^{-7i\pi/8}$ and $\zeta = r e^{-3i\pi/8}$ ($r > 0$), where $i e^{4i\arg} = -1$, yields $e^{-r^4}$ integrability, holomorphicity in $(T, Z) \in \mathbb{C}^2$, the linear PDE $\partial_T \tau = i\,\partial_Z^2 \tau$, and via integration by parts the third-order linear Pearcey ODE
   $$
   4\,\partial_Z^3 \tau + 2 T\,\partial_Z \tau - i Z\,\tau = 0.
   $$
   Shifting the contour vertically into the lower half-plane ($\zeta \mapsto \zeta - i c$ with $c > 0$) gives exponential decay $\partial_Z^k \tau(T, X + iY) \to 0$ as $X \to +\infty$ along every horizontal line $Y \in \mathbb{R}$.

2. **Wronskian monotonicity and zero-freeness in $\overline{\mathbb{C}}_+$ ([`WronskianZeroFree.lean`](lean/PearceyString/WronskianZeroFree.lean)).** For any entire solution $f$ of $4 f''' + 2 T f' - i z f = 0$ with real $T$, define the real-valued quadratic Wronskian form
   $$
   W_f(z) := 2 |f'(z)|^2 - 4\,\operatorname{Re}\!\left(f''(z)\overline{f(z)}\right) - T |f(z)|^2.
   $$
   Using the ODE, $\partial_X W_f(X + iY) = Y |f(X + iY)|^2$ for all $X, Y \in \mathbb{R}$. Since $f, f', f'' \to 0$ as $X \to +\infty$, integrating horizontally gives $W_f(X + iY) = -Y \int_X^\infty |f(s + iY)|^2\,ds \le 0$ for all $Y \ge 0$, with strict inequality $W_f(X + iY) < 0$ whenever $Y > 0$ and $f \not\equiv 0$, and $W_f(X) \equiv 0$ on $\mathbb{R}$.
   - If $Y > 0$ and $f(X + iY) = 0$, then $W_f(X + iY) = 2|f'(X + iY)|^2 \ge 0$, contradicting $W_f < 0$.
   - If $Y = 0$ and $f(X) = 0$, then $0 = W_f(X) = 2|f'(X)|^2$ forces $f'(X) = 0$ as well, hence $f''(X) \neq 0$ (otherwise uniqueness for the third-order linear ODE forces $f \equiv 0$). Differentiating $y \mapsto W_f(X + iy)$ at $y = 0$ gives $\partial_y W_f(X) = 0$ and $\partial_y^2 W_f(X) = 8|f''(X)|^2 > 0$, making $W_f(X + iy) > 0$ for small $y > 0$ and contradicting $W_f \le 0$ on $\overline{\mathbb{C}}_+$.
   This proves the general theorem `ne_zero_of_im_nonneg`, yielding $\tau(T, Z) \neq 0$ on all of $\{Z \in \mathbb{C} : \operatorname{Im} Z \ge 0\}$.

3. **Uniform steepest descent on $\overline{\mathbb{C}}_+$ ([`PearceyAsymptotics.lean`](lean/PearceyString/PearceyAsymptotics.lean)).** Define the logarithmic derivative
   $$
   \Lambda(T, Z) := 2 i\,\frac{\partial_Z \tau(T, Z)}{\tau(T, Z)} = U(T, Z) + i V(T, Z) \quad (Z \in \mathbb{R}).
   $$
   For $\operatorname{Im} Z \ge 0$ and $|Z| \ge R_0(T)$, write $Z = 4 s^3 e^{i\theta}$ with $\theta \in [0, \pi]$ and deform the integration contour by Cauchy's theorem to a three-piece steepest-descent triangle centered at the unique lower-half-plane saddle $z_0 = s e^{i(\theta - 2\pi)/3}$ with steepest direction $d = e^{i(-\pi/4 - \theta/3)}$. Because $\theta \in [0, \pi]$, the saddle angle stays inside $[-2\pi/3, -\pi/3]$ and the phase drop along both outer rays and the central Gaussian segment satisfies uniform quartic and quadratic decay bounds independent of $\theta$. This establishes that $\tau(T, Z) \neq 0$ for large $|Z|$ (supplying the nontriviality witness $\exists Z, \tau(T, Z) \neq 0$) and gives uniform bounds for all $\operatorname{Im} Z \ge 0$, $|Z| \ge R_0$:
   $$
   |\Lambda(T, Z)| \le C |Z|^{1/3}, \qquad |\partial_Z \Lambda(T, Z)| \le C |Z|^{-2/3}, \qquad |\partial_Z^2 \Lambda(T, Z)| \le C |Z|^{-1}.
   $$

4. **Hardy-space Cauchy reduction to a local complex ODE ([`HardyReduction.lean`](lean/PearceyString/HardyReduction.lean), [`StringEquation.lean`](lean/PearceyString/StringEquation.lean)).** For any function $F$ holomorphic on an open neighborhood of $\overline{\mathbb{C}}_+$ whose derivative vanishes uniformly on large upper semicircles and satisfies $\int_{|y - X| \ge \varepsilon} |F'(y)/(y - X)|\,dy < \infty$, integrating $F'(z)/(z - X)$ around an indented upper semicircle and taking $\varepsilon \downarrow 0$, $R \to \infty$ gives the exact principal-value identity
   $$
   |D_X|(\operatorname{Re} F)(X) = \partial_X(\operatorname{Im} F)(X), \qquad |D_X|(\operatorname{Im} F)(X) = -\partial_X(\operatorname{Re} F)(X).
   $$
   For $\Lambda(T, Z) = 2i\,\partial_Z \tau / \tau$:
   - The linear Pearcey ODE for $\tau$ transforms directly into the local complex second-order ODE
     $$
     Z + T\Lambda - \tfrac{1}{2}\Lambda^3 - 3i\,\Lambda\,\partial_Z\Lambda + 2\,\partial_Z^2\Lambda = 0.
     $$
   - The real-axis Wronskian identity $W_\tau(T, X) = 0$ transforms into the exact quadratic relation
     $$
     3 U^2 - V^2 - 4\,\partial_X V - 2 T = 0, \qquad\text{equivalently}\qquad U^2 = -\tfrac{1}{2}\operatorname{Re}(\Lambda^2) + 2\,\partial_X V + T.
     $$
   Applying the Hardy-space identity to $\Lambda$, $\Lambda^2$, and $\Lambda'$ (justified by the uniform $|Z|^{-2/3}$, $|Z|^{-1/3}$, and $|Z|^{-1}$ decay bounds in $\overline{\mathbb{C}}_+$) evaluates both nonlocal terms explicitly:
   $$
   |D_X| U = \partial_X V, \qquad |D_X|(U^2) = -\partial_X(U V) - 2\,\partial_X^2 U.
   $$
   Substituting these into the real part of the complex ODE and eliminating $V^2$ via $3 U^2 - V^2 - 4\,\partial_X V - 2 T = 0$ yields the Masoero–Raimondo–Antunes string equation (60) identically on $\mathbb{R}^2$. Taking the real part of $\partial_T \Lambda = i\,\partial_Z^2 \Lambda + \Lambda\,\partial_Z \Lambda$ (from $\partial_T \tau = i\,\partial_Z^2 \tau$) and combining with $\partial_X(3U^2 - V^2 - 4\partial_X V - 2T) = 0$ and $|D_X|U = \partial_X V$ proves the Benjamin–Ono PDE $\partial_T U + \partial_X(U^2) = \partial_X |D_X| U$.

## Lean results

The namespace is `PearceyString`.

| Theorem | Module | Statement |
| --- | --- | --- |
| Conjecture 9 (closed upper half-plane) | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearceyTau_ne_zero_upperHalfPlane (T : ℝ) {Z : ℂ} (hZ : 0 ≤ Z.im) : pearceyTau (T : ℂ) Z ≠ 0` |
| Conjecture 9 (real plane) | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearceyTau_ne_zero_real (T X : ℝ) : pearceyTau (T : ℂ) (X : ℂ) ≠ 0` |
| Conjecture 10 (nonlocal string equation) | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearcey_benjamin_ono_string_equation (T X : ℝ)` proves tail integrability on $\{y : \varepsilon \le \|y - X\|\}$ for all $\varepsilon > 0$, principal-value convergence `HasNonlocalD` for `pearceyU T` and `fun y => pearceyU T y ^ 2`, and `X - 2 * pearceyU T X * T + 4 * pearceyU T X ^ 3 - 6 * pearceyU T X * nonlocalD (pearceyU T) X - 3 * nonlocalD (fun y => pearceyU T y ^ 2) X - 4 * deriv (deriv (pearceyU T)) X = 0` |
| Benjamin–Ono PDE | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearcey_benjamin_ono_pde (T X : ℝ) : deriv (fun t : ℝ => pearceyU t X) T + deriv (fun y : ℝ => pearceyU T y ^ 2) X = deriv (nonlocalD (pearceyU T)) X` |
| General zero-freeness criterion | [`WronskianZeroFree.lean`](lean/PearceyString/WronskianZeroFree.lean) | `ne_zero_of_im_nonneg` proves $f(z) \neq 0$ for $\operatorname{Im} z \ge 0$ for any nontrivial entire solution of $4 f''' + 2 T f' - i z f = 0$ decaying as $\operatorname{Re} z \to +\infty$ |
| General Hardy-space reduction | [`HardyReduction.lean`](lean/PearceyString/HardyReduction.lean) | `benjamin_ono_string_of_complex_ode` reduces the nonlocal Benjamin–Ono string equation to the local complex ODE and real-axis Wronskian identity for any upper-half-plane holomorphic $\Lambda$ with semicircle decay |
| Uniform upper-half-plane asymptotics | [`PearceyAsymptotics.lean`](lean/PearceyString/PearceyAsymptotics.lean) | `pearceyLambda_bounds_upperHalfPlane (T : ℝ)` establishes uniform $O(\|Z\|^{1/3})$, $O(\|Z\|^{-2/3})$, and $O(\|Z\|^{-1})$ bounds on $\Lambda$, $\Lambda'$, $\Lambda''$ across $\operatorname{Im} Z \ge 0$, $\|Z\| \ge R_0$ |
| Complex ODE & Wronskian identity | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearceyLambda_complex_ode` and `pearceyUV_wronskian_identity` |

## Verification

On 29 December 2026 the full check of all nine registered theorem roots compiled cleanly under `-DwarningAsError=true` with no `sorry` and no code comments, and reported only the three standard axioms `[propext, Classical.choice, Quot.sound]`. The Lean paranoid, `con-leche`, `con-ron`, and default Lean kernels accepted all 50,636 exported declarations. The pinned toolchain is `leanprover/lean4:nightly-2026-12-13`.

Run the following at the repository root with the pinned toolchain:

```sh
sh scripts/bootstrap.sh +PearceyString
sh scripts/verify.sh pearcey-string
```

The second command builds `PearceyString`, generates the nine theorem checks from the registry, verifies `#print axioms` against `[propext, Classical.choice, Quot.sound]`, exports the roots via `leanexport`, and replays the export with `lake check --from-export … --paranoid`. The [root module](lean/PearceyString.lean) imports all five submodules.
