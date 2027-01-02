# Parity and spectral estimates on boxes

Proof sketch. See the [theorem statements and Lean sources](../PROOF.md).

1. **Pullback and orthogonal parity decomposition** ([Rescaling.lean](../lean/ClampedPlate/Rescaling.lean)):
   By homogeneity, reduce to unit area ($ab = 1$) or unit volume ($abc = 1$). Pulling back $u \in C_c^\infty(\Omega_a)$ to $U \in C_c^\infty((-1/2, 1/2)^d)$ diagonalizes the rescaled Hessian energy $\int_{\Omega_a} (\Delta u)^2 = \sum_{i,j} a_i^{-2} a_j^{-2} \int (\partial_i \partial_j U)^2$. Splitting $U$ successively into even and odd parts along each coordinate axis decomposes both the numerator and denominator orthogonally into reflection sectors.

2. **Abstract harmonic-mean symmetry-gap theorem** ([HarmonicGap.lean](../lean/ClampedPlate/HarmonicGap.lean)):
   On the all-even sector, split $U = v + w$ into its $S_d$-symmetric average $v$ and mean-zero remainder $w$. For any family of nonnegative excess quadratic forms $P_i$ satisfying Cauchy–Schwarz $(P_i(v,w))^2 \le P_i[v] P_i[w]$, symmetry $P_i[v] = P[v]/d$, and orthogonality $\sum_i P_i(v,w) = 0$, every choice of weights $c_i > \phi$ satisfies
   ```math
   \sum_{i=1}^d c_i P_i[v + w] \ge \left(\phi + \frac{d}{\sum_{i=1}^d (c_i - \phi)^{-1}}\right) \sum_{i=1}^d P_i[v] + \phi \sum_{i=1}^d P_i[w].
   ```
   The harmonic-mean factor trades cross-term cancellation against the $S_d$-antisymmetric spectral gap of $w$ without losing the sharp leading order near $a = b$ (or $a = b = c$).

3. **Rational multivariate Fourier boundary cascade** ([FourierEngine.lean](../lean/ClampedPlate/FourierEngine.lean), [SpectralBounds.lean](../lean/ClampedPlate/SpectralBounds.lean)):
   Expanding $U \in C_c^\infty((-1/2, 1/2)^d)$ in the orthonormal Fourier basis $e^{2\pi i k \cdot x}$ on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$, the clamped boundary condition $U = 0$ on $\partial(-1/2, 1/2)^d$ enforces $\sum_{m \in \mathbb{Z}} (-1)^m \hat{U}(k[j \mapsto m]) = 0$ along every coordinate line, while reflection symmetry / $S_d$-antisymmetry annihilates low-frequency modes. Applying Cauchy–Schwarz with rational telescoping series yields explicit spectral lower bounds:
   - 1D Dirichlet Poincaré ($\pi^2$), 1D clamped beam ($5\pi^4$, odd $16\pi^4$), 1D clamped buckling ($4\pi^2$, odd $8\pi^2$);
   - 2D even-antisymmetric vibrating gap: $\int (w_{xx}^2 + w_{yy}^2) \ge 80\pi^4 \int w^2$ (`anti2d_vibrating_gap`);
   - 2D even-antisymmetric buckling gap: $\int (w_{xx}^2 + w_{yy}^2) \ge 10\pi^2 \int |\nabla w|^2$ (`anti2d_buckling_gap`);
   - 3D even $S_3$-mean-zero vibrating gap: $\int (w_{xx}^2 + w_{yy}^2 + w_{zz}^2) \ge 40\pi^4 \int w^2$ (`anti3d_vibrating_gap`).

4. **Unit-cube upper and lower bounds by mollified trial functions** ([TrialBound.lean](../lean/ClampedPlate/TrialBound.lean)):
   Mollifying the rescaled $C^1$ piecewise-$`C^2`$ product profile $\prod_{j=1}^d (1 + \cos(2\pi x_j))\mathbf{1}_{|x_j| < 1/2}$ via Jensen's inequality yields rigorous $C_c^\infty$ upper bounds matching the Fourier lower bounds:
   ```math
   12\pi^4 \le \Lambda_1(1,1) \le \frac{128}{9}\pi^4, \qquad 5\pi^2 \le \Lambda_{\mathrm{buck}}(1,1) \le \frac{16}{3}\pi^2, \qquad 21\pi^4 \le \Lambda_1^{(3)}(1,1,1) \le \frac{80}{3}\pi^4.
   ```

5. **Sector assembly** ([VibratingPlate.lean](../lean/ClampedPlate/VibratingPlate.lean), [BucklingPlate.lean](../lean/ClampedPlate/BucklingPlate.lean), [VibratingCuboid.lean](../lean/ClampedPlate/VibratingCuboid.lean)):
   Combining the odd-sector bounds, the harmonic-mean symmetry-gap inequality on the all-even sector, and the unit-cube upper bounds closes the quantitative isochoric stability inequalities for all side lengths. Strict equality characterization and fixed-perimeter / fixed-surface-area optimality follow immediately from homogeneity and AM–GM.
