# Buoso–Freitas Conjectures: Clamped Rectangular Plates and Cuboids

**Full resolution with quantitative stability.** Among all open rectangles of fixed area (or fixed perimeter), the square uniquely minimizes both the first Dirichlet biharmonic (vibrating clamped plate) eigenvalue $\Lambda_1$ and the first clamped buckling eigenvalue $\Lambda_{\mathrm{buck}}$. Among all open three-dimensional rectangular cuboids of fixed volume (or fixed surface area), the cube uniquely minimizes the first Dirichlet biharmonic eigenvalue $\Lambda_1^{(3)}$. Each area/volume inequality is proved with an explicit quantitative stability deficit.

[Buoso–Freitas, *PAMS* 148 (2020), `arXiv:1908.06483`](https://arxiv.org/abs/1908.06483) · [Krejčiřík–Lotoreichik–Sannipoli (Dec 2026), `arXiv:2612.22194`](https://arxiv.org/abs/2612.22194) · [Problem statement](docs/problem_statement.md) · [Definitions](lean/ClampedPlate/Statement.lean) · [Statement audit](docs/statement_audit.md)

## Statement and scope

For $d \ge 2$ and positive side lengths $a = (a_1, \dots, a_d) \in (0, \infty)^d$, let
$$\Omega_a = \prod_{i=1}^d \left(-\frac{a_i}{2}, \frac{a_i}{2}\right) \subset \mathbb{R}^d.$$
Define the first Dirichlet biharmonic (clamped vibrating plate) eigenvalue and the first clamped buckling eigenvalue via their Rayleigh quotients on $C_c^\infty(\Omega_a)$ (dense in $H_0^2(\Omega_a)$):
$$\Lambda_1(\Omega_a) = \inf_{\substack{u \in C_c^\infty(\Omega_a) \\ \int_{\Omega_a} u^2 > 0}} \frac{\int_{\Omega_a} (\Delta u)^2 \, dx}{\int_{\Omega_a} u^2 \, dx}, \qquad \Lambda_{\mathrm{buck}}(\Omega_a) = \inf_{\substack{u \in C_c^\infty(\Omega_a) \\ \int_{\Omega_a} |\nabla u|^2 > 0}} \frac{\int_{\Omega_a} (\Delta u)^2 \, dx}{\int_{\Omega_a} |\nabla u|^2 \, dx}.$$

Write $\Lambda_1(a, b) = \Lambda_1(\Omega_{(a,b)})$, $\Lambda_{\mathrm{buck}}(a, b) = \Lambda_{\mathrm{buck}}(\Omega_{(a,b)})$, and $\Lambda_1^{(3)}(a, b, c) = \Lambda_1(\Omega_{(a,b,c)})$.

1. **2D vibrating clamped plate** ($a, b > 0$):
   $$\Lambda_1(a, b) - \Lambda_1(\sqrt{ab}, \sqrt{ab}) \ge \frac{7}{2}\pi^4\left(a^{-4} + b^{-4} - 2(ab)^{-2}\right),$$
   $$\Lambda_1(a, b) \ge \Lambda_1(\sqrt{ab}, \sqrt{ab}) \ge \Lambda_1\!\left(\frac{a+b}{2}, \frac{a+b}{2}\right),$$
   with equality in either inequality if and only if $a = b$.

2. **2D clamped buckling plate** ($a, b > 0$):
   $$\Lambda_{\mathrm{buck}}(a, b) - \Lambda_{\mathrm{buck}}(\sqrt{ab}, \sqrt{ab}) \ge \frac{1}{12}\pi^2\left(a^{-2} + b^{-2} - 2(ab)^{-1}\right),$$
   $$\Lambda_{\mathrm{buck}}(a, b) \ge \Lambda_{\mathrm{buck}}(\sqrt{ab}, \sqrt{ab}) \ge \Lambda_{\mathrm{buck}}\!\left(\frac{a+b}{2}, \frac{a+b}{2}\right),$$
   with equality in either inequality if and only if $a = b$.

3. **3D vibrating clamped cuboid** ($a, b, c > 0$, $g = (abc)^{1/3}$, $s = \sqrt{(ab + bc + ca)/3}$):
   $$\Lambda_1^{(3)}(a, b, c) - \Lambda_1^{(3)}(g, g, g) \ge \frac{5}{18}\pi^4\left(a^{-4} + b^{-4} + c^{-4} - 3g^{-4}\right),$$
   $$\Lambda_1^{(3)}(a, b, c) \ge \Lambda_1^{(3)}(g, g, g) \ge \Lambda_1^{(3)}(s, s, s),$$
   with equality in either inequality if and only if $a = b = c$.

## Proof

All three problems are resolved by one unified framework requiring no numerical approximation of $\pi$, no transcendental root finding, and no sign assumption on ground states.

1. **Pullback and orthogonal parity decomposition** ([Rescaling.lean](lean/ClampedPlate/Rescaling.lean)):
   By homogeneity, reduce to unit area ($ab = 1$) or unit volume ($abc = 1$). Pulling back $u \in C_c^\infty(\Omega_a)$ to $U \in C_c^\infty((-1/2, 1/2)^d)$ diagonalizes the rescaled Hessian energy $\int_{\Omega_a} (\Delta u)^2 = \sum_{i,j} a_i^{-2} a_j^{-2} \int (\partial_i \partial_j U)^2$. Splitting $U$ successively into even and odd parts along each coordinate axis decomposes both the numerator and denominator orthogonally into reflection sectors.

2. **Abstract harmonic-mean symmetry-gap theorem** ([HarmonicGap.lean](lean/ClampedPlate/HarmonicGap.lean)):
   On the all-even sector, split $U = v + w$ into its $S_d$-symmetric average $v$ and mean-zero remainder $w$. For any family of nonnegative excess quadratic forms $P_i$ satisfying Cauchy–Schwarz $(P_i(v,w))^2 \le P_i[v] P_i[w]$, symmetry $P_i[v] = P[v]/d$, and orthogonality $\sum_i P_i(v,w) = 0$, every choice of weights $c_i > \phi$ satisfies
   $$\sum_{i=1}^d c_i P_i[v + w] \ge \left(\phi + \frac{d}{\sum_{i=1}^d (c_i - \phi)^{-1}}\right) \sum_{i=1}^d P_i[v] + \phi \sum_{i=1}^d P_i[w].$$
   The harmonic-mean factor trades cross-term cancellation against the $S_d$-antisymmetric spectral gap of $w$ without losing the sharp leading order near $a = b$ (or $a = b = c$).

3. **Rational multivariate Fourier boundary cascade** ([FourierEngine.lean](lean/ClampedPlate/FourierEngine.lean), [SpectralBounds.lean](lean/ClampedPlate/SpectralBounds.lean)):
   Expanding $U \in C_c^\infty((-1/2, 1/2)^d)$ in the orthonormal Fourier basis $e^{2\pi i k \cdot x}$ on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$, the clamped boundary condition $U = 0$ on $\partial(-1/2, 1/2)^d$ enforces $\sum_{m \in \mathbb{Z}} (-1)^m \hat{U}(k[j \mapsto m]) = 0$ along every coordinate line, while reflection symmetry / $S_d$-antisymmetry annihilates low-frequency modes. Applying Cauchy–Schwarz with rational telescoping series yields explicit spectral lower bounds:
   - 1D Dirichlet Poincaré ($\pi^2$), 1D clamped beam ($5\pi^4$, odd $16\pi^4$), 1D clamped buckling ($4\pi^2$, odd $8\pi^2$);
   - 2D even-antisymmetric vibrating gap: $\int (w_{xx}^2 + w_{yy}^2) \ge 80\pi^4 \int w^2$ (`anti2d_vibrating_gap`);
   - 2D even-antisymmetric buckling gap: $\int (w_{xx}^2 + w_{yy}^2) \ge 10\pi^2 \int |\nabla w|^2$ (`anti2d_buckling_gap`);
   - 3D even $S_3$-mean-zero vibrating gap: $\int (w_{xx}^2 + w_{yy}^2 + w_{zz}^2) \ge 40\pi^4 \int w^2$ (`anti3d_vibrating_gap`).

4. **Unit-cube upper and lower bounds by mollified trial functions** ([TrialBound.lean](lean/ClampedPlate/TrialBound.lean)):
   Mollifying the rescaled $C^1$ piecewise-$C^2$ product profile $\prod_{j=1}^d (1 + \cos(2\pi x_j))\mathbf{1}_{|x_j| < 1/2}$ via Jensen's inequality yields rigorous $C_c^\infty$ upper bounds matching the Fourier lower bounds:
   $$12\pi^4 \le \Lambda_1(1,1) \le \frac{128}{9}\pi^4, \qquad 5\pi^2 \le \Lambda_{\mathrm{buck}}(1,1) \le \frac{16}{3}\pi^2, \qquad 21\pi^4 \le \Lambda_1^{(3)}(1,1,1) \le \frac{80}{3}\pi^4.$$

5. **Sector assembly** ([VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean), [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean), [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean)):
   Combining the odd-sector bounds, the harmonic-mean symmetry-gap inequality on the all-even sector, and the unit-cube upper bounds closes the quantitative isochoric stability inequalities for all side lengths. Strict equality characterization and fixed-perimeter / fixed-surface-area optimality follow immediately from homogeneity and AM–GM.

## Lean results

The namespace is `ClampedPlate`.

| Theorem | File | Statement |
| --- | --- | --- |
| `harmonic_mean_symmetry_gap` | [HarmonicGap.lean](lean/ClampedPlate/HarmonicGap.lean) | Abstract finite-family harmonic-mean symmetry-gap inequality for weights $c_i > \phi$. |
| `clampedPlate2D_isochoric_stability` | [VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean) | `ClampedPlate2DIsochoricStability`: $\Lambda_1(\sqrt{ab},\sqrt{ab}) + \frac{7}{2}\pi^4(a^{-4}+b^{-4}-2(ab)^{-2}) \le \Lambda_1(a,b)$. |
| `clampedPlate2D_isochoric` | [VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean) | `ClampedPlate2DIsochoric`: $\Lambda_1(\sqrt{ab},\sqrt{ab}) \le \Lambda_1(a,b)$ with equality iff $a = b$. |
| `clampedPlate2D_isoperimetric` | [VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean) | `ClampedPlate2DIsoperimetric`: $\Lambda_1(\frac{a+b}{2},\frac{a+b}{2}) \le \Lambda_1(a,b)$ with equality iff $a = b$. |
| `clampedBuckling2D_isochoric_stability` | [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean) | `ClampedBuckling2DIsochoricStability`: $\Lambda_{\mathrm{buck}}(\sqrt{ab},\sqrt{ab}) + \frac{1}{12}\pi^2(a^{-2}+b^{-2}-2(ab)^{-1}) \le \Lambda_{\mathrm{buck}}(a,b)$. |
| `clampedBuckling2D_isochoric` | [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean) | `ClampedBuckling2DIsochoric`: $\Lambda_{\mathrm{buck}}(\sqrt{ab},\sqrt{ab}) \le \Lambda_{\mathrm{buck}}(a,b)$ with equality iff $a = b$. |
| `clampedBuckling2D_isoperimetric` | [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean) | `ClampedBuckling2DIsoperimetric`: $\Lambda_{\mathrm{buck}}(\frac{a+b}{2},\frac{a+b}{2}) \le \Lambda_{\mathrm{buck}}(a,b)$ with equality iff $a = b$. |
| `clampedPlate3D_isochoric_stability` | [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean) | `ClampedPlate3DIsochoricStability`: $\Lambda_1^{(3)}(g,g,g) + \frac{5}{18}\pi^4(a^{-4}+b^{-4}+c^{-4}-3g^{-4}) \le \Lambda_1^{(3)}(a,b,c)$. |
| `clampedPlate3D_isochoric` | [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean) | `ClampedPlate3DIsochoric`: $\Lambda_1^{(3)}(g,g,g) \le \Lambda_1^{(3)}(a,b,c)$ with equality iff $a = b = c$. |
| `clampedPlate3D_isoperimetric` | [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean) | `ClampedPlate3DIsoperimetric`: $\Lambda_1^{(3)}(s,s,s) \le \Lambda_1^{(3)}(a,b,c)$ with equality iff $a = b = c$. |

## Verification

On 29 December 2026 the build of `ClampedPlate` succeeded with `-K leanOptions.warningAsError=true` (zero warnings, zero errors), the `#print axioms` audit of all 10 theorem roots reported only `propext`, `Classical.choice`, and `Quot.sound`, and all four bundled kernels (`leanchecker-paranoid`, `con-leche`, `con-ron`, and Lean's default kernel) accepted the `leanexport` output (51,540 declarations, 10 exported theorem roots). The pinned toolchain is `leanprover/lean4:nightly-2026-12-13`.

Run the following at the repository root with the pinned toolchain:

```sh
lake build ClampedPlate -K leanOptions.warningAsError=true
sh scripts/verify.sh clamped-plate
```

The second command generates the `#print axioms` audit for all 10 theorem roots from `scripts/targets.parquet`, checks that every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`, exports all 10 theorem roots via `leanexport`, and replays the export through `lake check --from-export … --paranoid`. The [root module](lean/ClampedPlate.lean) imports every Lean file in `lean/ClampedPlate/`.
