# The Pearcey integral and the boundary equation

Proof sketch. See the [theorem statements and Lean sources](../PROOF.md).

1. **Linear ODE, contour shift, and right-half-line decay ([`PearceyIntegral.lean`](../lean/PearceyString/PearceyIntegral.lean)).** Parametrizing $\tau(T, Z)$ along the two rays $\zeta = r e^{-7i\pi/8}$ and $\zeta = r e^{-3i\pi/8}$ ($r > 0$), where $i e^{4i\arg} = -1$, yields $e^{-r^4}$ integrability, holomorphicity in $(T, Z) \in \mathbb{C}^2$, the linear PDE $`\partial_T \tau = i\,\partial_Z^2 \tau`$, and via integration by parts the third-order linear Pearcey ODE
   ```math
   4\,\partial_Z^3 \tau + 2 T\,\partial_Z \tau - i Z\,\tau = 0.
   ```
   Shifting the contour vertically into the lower half-plane ($\zeta \mapsto \zeta - i c$ with $c > 0$) gives exponential decay $\partial_Z^k \tau(T, X + iY) \to 0$ as $X \to +\infty$ along every horizontal line $Y \in \mathbb{R}$.

2. **Wronskian monotonicity and zero-freeness in $`\overline{\mathbb{C}}_+`$ ([`WronskianZeroFree.lean`](../lean/PearceyString/WronskianZeroFree.lean)).** For any entire solution $f$ of $4 f''' + 2 T f' - i z f = 0$ with real $T$, define the real-valued quadratic Wronskian form
   ```math
   W_f(z) := 2 |f'(z)|^2 - 4\,\mathop{\mathrm{Re}}\!\left(f''(z)\overline{f(z)}\right) - T |f(z)|^2.
   ```
   Using the ODE, $\partial_X W_f(X + iY) = Y |f(X + iY)|^2$ for all $X, Y \in \mathbb{R}$. Since $f, f', f'' \to 0$ as $X \to +\infty$, integrating horizontally gives $`W_f(X + iY) = -Y \int_X^\infty |f(s + iY)|^2\,ds \le 0`$ for all $Y \ge 0$, with strict inequality $W_f(X + iY) < 0$ whenever $Y > 0$ and $f \not\equiv 0$, and $W_f(X) \equiv 0$ on $\mathbb{R}$.
   - If $Y > 0$ and $f(X + iY) = 0$, then $W_f(X + iY) = 2|f'(X + iY)|^2 \ge 0$, contradicting $W_f < 0$.
   - If $Y = 0$ and $f(X) = 0$, then $0 = W_f(X) = 2|f'(X)|^2$ forces $f'(X) = 0$ as well, hence $f''(X) \neq 0$ (otherwise uniqueness for the third-order linear ODE forces $f \equiv 0$). Differentiating $y \mapsto W_f(X + iy)$ at $y = 0$ gives $\partial_y W_f(X) = 0$ and $\partial_y^2 W_f(X) = 8|f''(X)|^2 > 0$, making $W_f(X + iy) > 0$ for small $y > 0$ and contradicting $W_f \le 0$ on $\overline{\mathbb{C}}_+$.
   This proves the general theorem `ne_zero_of_im_nonneg`, yielding $\tau(T, Z) \neq 0$ on all of $`\{Z \in \mathbb{C} : \mathop{\mathrm{Im}} Z \ge 0\}`$.

3. **Uniform steepest descent on $`\overline{\mathbb{C}}_+`$ ([`PearceyAsymptotics.lean`](../lean/PearceyString/PearceyAsymptotics.lean)).** Define the logarithmic derivative
   ```math
   \Lambda(T, Z) := 2 i\,\frac{\partial_Z \tau(T, Z)}{\tau(T, Z)} = U(T, Z) + i V(T, Z) \quad (Z \in \mathbb{R}).
   ```
   For $\mathop{\mathrm{Im}} Z \ge 0$ and $|Z| \ge R_0(T)$, write $Z = 4 s^3 e^{i\theta}$ with $\theta \in [0, \pi]$ and deform the integration contour by Cauchy's theorem to a three-piece steepest-descent triangle centered at the unique lower-half-plane saddle $z_0 = s e^{i(\theta - 2\pi)/3}$ with steepest direction $d = e^{i(-\pi/4 - \theta/3)}$. Because $\theta \in [0, \pi]$, the saddle angle stays inside $[-2\pi/3, -\pi/3]$ and the phase drop along both outer rays and the central Gaussian segment satisfies uniform quartic and quadratic decay bounds independent of $\theta$. This establishes that $\tau(T, Z) \neq 0$ for large $|Z|$ (supplying the nontriviality witness $\exists Z, \tau(T, Z) \neq 0$) and gives uniform bounds for all $\mathop{\mathrm{Im}} Z \ge 0$, $|Z| \ge R_0$:
   ```math
   |\Lambda(T, Z)| \le C |Z|^{1/3}, \qquad |\partial_Z \Lambda(T, Z)| \le C |Z|^{-2/3}, \qquad |\partial_Z^2 \Lambda(T, Z)| \le C |Z|^{-1}.
   ```

4. **Hardy-space Cauchy reduction to a local complex ODE ([`HardyReduction.lean`](../lean/PearceyString/HardyReduction.lean), [`StringEquation.lean`](../lean/PearceyString/StringEquation.lean)).** For any function $F$ holomorphic on an open neighborhood of $`\overline{\mathbb{C}}_+`$ whose derivative vanishes uniformly on large upper semicircles and satisfies $`\int_{|y - X| \ge \varepsilon} |F'(y)/(y - X)|\,dy < \infty`$, integrating $F'(z)/(z - X)$ around an indented upper semicircle and taking $\varepsilon \downarrow 0$, $R \to \infty$ gives the exact principal-value identity
   ```math
   |D_X|(\mathop{\mathrm{Re}} F)(X) = \partial_X(\mathop{\mathrm{Im}} F)(X), \qquad |D_X|(\mathop{\mathrm{Im}} F)(X) = -\partial_X(\mathop{\mathrm{Re}} F)(X).
   ```
   For $`\Lambda(T, Z) = 2i\,\partial_Z \tau / \tau`$:
   - The linear Pearcey ODE for $\tau$ transforms directly into the local complex second-order ODE
     ```math
     Z + T\Lambda - \tfrac{1}{2}\Lambda^3 - 3i\,\Lambda\,\partial_Z\Lambda + 2\,\partial_Z^2\Lambda = 0.
     ```
   - The real-axis Wronskian identity $W_\tau(T, X) = 0$ transforms into the exact quadratic relation
     ```math
     3 U^2 - V^2 - 4\,\partial_X V - 2 T = 0, \qquad\text{equivalently}\qquad U^2 = -\tfrac{1}{2}\mathop{\mathrm{Re}}(\Lambda^2) + 2\,\partial_X V + T.
     ```
   Applying the Hardy-space identity to $\Lambda$, $\Lambda^2$, and $\Lambda'$ (justified by the uniform $|Z|^{-2/3}$, $|Z|^{-1/3}$, and $|Z|^{-1}$ decay bounds in $\overline{\mathbb{C}}_+$) evaluates both nonlocal terms explicitly:
   ```math
   |D_X| U = \partial_X V, \qquad |D_X|(U^2) = -\partial_X(U V) - 2\,\partial_X^2 U.
   ```
   Substituting these into the real part of the complex ODE and eliminating $V^2$ via $`3 U^2 - V^2 - 4\,\partial_X V - 2 T = 0`$ yields the Masoero–Raimondo–Antunes string equation (60) identically on $\mathbb{R}^2$. Taking the real part of $`\partial_T \Lambda = i\,\partial_Z^2 \Lambda + \Lambda\,\partial_Z \Lambda`$ (from $`\partial_T \tau = i\,\partial_Z^2 \tau`$) and combining with $\partial_X(3U^2 - V^2 - 4\partial_X V - 2T) = 0$ and $|D_X|U = \partial_X V$ proves the Benjamin–Ono PDE $\partial_T U + \partial_X(U^2) = \partial_X |D_X| U$.
