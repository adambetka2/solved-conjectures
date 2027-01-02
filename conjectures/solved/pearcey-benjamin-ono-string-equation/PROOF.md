# Blackstone–Miller–Mitchell 1.9 and 1.10 · The Pearcey integral and the Benjamin–Ono string equation

For real $T$, the Pearcey integral $\tau(T,Z)$ has no zeros on $\mathop{\mathrm{Im}} Z\ge 0$. Its real-axis profile satisfies the string equation at every real $X$. Both principal values exist, with integrable tails outside every neighborhood of $X$.

[Blackstone–Miller–Mitchell, *Commun. Math. Phys.* **407** (2026), no. 3, Paper No. 60](https://doi.org/10.1007/s00220-025-05506-z) ([`arXiv:2410.21581`](https://arxiv.org/abs/2410.21581)) · [Masoero–Raimondo–Antunes, *Physica D* **292–293** (2015), 1–7](https://doi.org/10.1016/j.physd.2014.09.007) ([`arXiv:1312.3880`](https://arxiv.org/abs/1312.3880)) · [Root module](lean/PearceyString.lean) · [Main theorems](lean/PearceyString/StringEquation.lean)

## Statement and scope

The Benjamin–Ono equation
```math
\partial_t u + \partial_x (u^2) = \epsilon\,\partial_x |D_x| u, \qquad |D_x| f(x) := -\frac{1}{\pi}\,\mathrm{P.V.}\int_{\mathbb{R}} \frac{f'(y)\,dy}{y - x},
```
models one-dimensional internal gravity waves on the pycnocline of a deep stratified two-layer fluid ([Blackstone–Gassot–Gérard–Miller, *Séminaire Laurent Schwartz* (2023–2024), Exp. No. VI](https://doi.org/10.5802/slsedp.169)). Near a generic gradient catastrophe in the small-dispersion limit $\epsilon \downarrow 0$, Blackstone, Miller, and Mitchell (*CMP* **407**, 2026, eqs. (51)–(52)) define the entire Pearcey integral
```math
\tau(T, Z) := \int_{\infty e^{-7i\pi/8}}^{\infty e^{-3i\pi/8}} e^{i(\zeta^4 - T\zeta^2 - Z\zeta)}\,d\zeta, \qquad (T, Z) \in \mathbb{C}^2,
```
and the real-valued universal profile
```math
U(T, X) := -2\,\mathop{\mathrm{Im}}\!\left(\frac{\partial_X \tau(T, X)}{\tau(T, X)}\right), \qquad (T, X) \in \mathbb{R}^2.
```
The two conjectures concern the following properties.

1. **Conjecture 1.9 (real nonvanishing).** $\tau(T, X) \neq 0$ for all $(T, X) \in \mathbb{R}^2$.
2. **Conjecture 1.10 (nonlocal Benjamin–Ono string equation).** Assuming Conjecture 1.9, $U(T, X)$ is a global solution of the Masoero–Raimondo–Antunes nonlocal ODE
   ```math
   X - 2 U T + 4 U^3 - 6 U |D_X| U - 3 |D_X|(U^2) - 4 \partial_X^2 U = 0
   ```
   for all $(T, X) \in \mathbb{R}^2$.

For related work on the real-axis question, see [Gassot, Gérard and Miller, §3.3.1, reference 21](https://arxiv.org/html/2610.00770v1). They cite work in preparation by Z. Cheng.

## Proof sketch

The [contour integral](lean/PearceyString/PearceyIntegral.lean) satisfies $4f'''+2Tf'-iZf=0$ and decays to the right on horizontal lines. For $Z=X+iY$, the quantity $W=2|f'|^2-4\mathop{\mathrm{Re}}(f''\bar f)-T|f|^2$ satisfies $\partial_X W=Y|f|^2$. Thus $W<0$ for $Y>0$, whereas a zero would give $W\ge0$. At a real zero both $f$ and $f'$ would vanish. The [boundary argument](lean/PearceyString/WronskianZeroFree.lean) compares the normal derivative of $W$ there with the integral of $|f|^2$ on the right half-line.

The [asymptotic bounds](lean/PearceyString/PearceyAsymptotics.lean) justify the [Cauchy integral reduction](lean/PearceyString/HardyReduction.lean) for the logarithmic derivative. Taking boundary values converts its complex differential equation into the stated nonlocal equation.

## Lean results

The namespace is `PearceyString`.

| Theorem | Module | Statement |
| --- | --- | --- |
| Conjecture 1.9 (closed upper half-plane) | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearceyTau_ne_zero_upperHalfPlane (T : ℝ) {Z : ℂ} (hZ : 0 ≤ Z.im) : pearceyTau (T : ℂ) Z ≠ 0` |
| Conjecture 1.9 (real plane) | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearceyTau_ne_zero_real (T X : ℝ) : pearceyTau (T : ℂ) (X : ℂ) ≠ 0` |
| Conjecture 1.10 (nonlocal string equation) | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearcey_benjamin_ono_string_equation (T X : ℝ)` proves tail integrability on $`\{y : \varepsilon \le \|y - X\|\}`$ for all $\varepsilon > 0$, principal-value convergence `HasNonlocalD` for `pearceyU T` and `fun y => pearceyU T y ^ 2`, and `X - 2 * pearceyU T X * T + 4 * pearceyU T X ^ 3 - 6 * pearceyU T X * nonlocalD (pearceyU T) X - 3 * nonlocalD (fun y => pearceyU T y ^ 2) X - 4 * deriv (deriv (pearceyU T)) X = 0` |
| Benjamin–Ono PDE | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearcey_benjamin_ono_pde (T X : ℝ) : deriv (fun t : ℝ => pearceyU t X) T + deriv (fun y : ℝ => pearceyU T y ^ 2) X = deriv (nonlocalD (pearceyU T)) X` |
| General zero-freeness criterion | [`WronskianZeroFree.lean`](lean/PearceyString/WronskianZeroFree.lean) | `ne_zero_of_im_nonneg` proves $f(z) \neq 0$ for $\mathop{\mathrm{Im}} z \ge 0$ for any nontrivial entire solution of $4 f''' + 2 T f' - i z f = 0$ decaying as $\mathop{\mathrm{Re}} z \to +\infty$ |
| General Hardy-space reduction | [`HardyReduction.lean`](lean/PearceyString/HardyReduction.lean) | `benjamin_ono_string_of_complex_ode` reduces the nonlocal Benjamin–Ono string equation to the local complex ODE and real-axis Wronskian identity for any upper-half-plane holomorphic $\Lambda$ with semicircle decay |
| Uniform upper-half-plane asymptotics | [`PearceyAsymptotics.lean`](lean/PearceyString/PearceyAsymptotics.lean) | `pearceyLambda_bounds_upperHalfPlane (T : ℝ)` establishes uniform $`O(\|Z\|^{1/3})`$, $`O(\|Z\|^{-2/3})`$, and $`O(\|Z\|^{-1})`$ bounds on $\Lambda$, $\Lambda'$, $\Lambda''$ across $\mathop{\mathrm{Im}} Z \ge 0$, $`\|Z\| \ge R_0`$ |
| Complex ODE & Wronskian identity | [`StringEquation.lean`](lean/PearceyString/StringEquation.lean) | `pearceyLambda_complex_ode` and `pearceyUV_wronskian_identity` |

[Detailed proof sketch](docs/pearcey_asymptotics.md)

## Verification

Run `lake build PearceyString` and `sh scripts/verify.sh pearcey-string` from the repository root. The axiom audit covers 9 registered declarations and permits only `propext`, `Classical.choice` and `Quot.sound`.
