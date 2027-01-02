# Compliance parameters and comparison estimates

[Statement and scope](../PROOF.md)

Fix $n \ge 2$, $\mathbb{S}^n = \mathop{\mathrm{SymMat}}(n)$ equipped with the Frobenius inner product $\langle A, B \rangle = \sum_{i,j} A_{ij} B_{ij}$, and the isotropic two-phase compliance parameters
```math
\mu_A = \frac{1}{6} < \frac{1}{2} = \mu_B, \qquad \kappa_A(n) = \frac{1}{3n} < \frac{1}{n} = \kappa_B(n), \qquad \ell = -1,
```
for which the two-phase compliance integrand simplifies to
```math
F(\tau) = \min\bigl(3\|\tau\|^2 - 1,\; \|\tau\|^2\bigr) = \|\tau\|^2 + \phi(\tau), \qquad \phi(\tau) = \min\bigl(2\|\tau\|^2 - 1,\; 0\bigr).
```

1. **Locked statement and Hooke–compliance inversion** ([Statement.lean](../lean/AllaireCompliance/Statement.lean)):
   - `isotropicHooke_isotropicCompliance` and `isotropicCompliance_isotropicHooke`: for $n \ne 0$, $\mu \ne 0$, $\kappa \ne 0$, the isotropic Hooke tensor $A\xi = 2\mu\xi + (\kappa - \frac{2\mu}{n})(\mathop{\mathrm{tr}}\xi)I_n$ and compliance tensor $A^{-1}\tau = \frac{1}{2\mu}\tau + (\frac{1}{n^2\kappa} - \frac{1}{2n\mu})(\mathop{\mathrm{tr}}\tau)I_n$ are exact inverses.
   - `AllaireLocalGlobalConjectureDim n` and `AllaireLocalGlobalConjecture`: every strong-$`L^2`$ local minimizer of $`\mathcal{I}_\ell(\tau) = \int_\Omega Q_{\mathrm{div}} F(\tau(x))\,dx`$ over $`\mathcal{S}_f = \{\tau \in L^2(\Omega; \mathbb{S}^n) : -\mathop{\mathrm{div}}\tau = f\}`$ on a bounded open set $\Omega \subset \mathbb{R}^n$ with $f \in L^2(\Omega; \mathbb{R}^n)$ and ordered isotropic phases $0 < \mu_A \le \mu_B$, $0 < \kappa_A \le \kappa_B$ is a global minimizer.

2. **Pointwise matrix, minorant, and parameter bounds** ([MatrixBounds.lean](../lean/AllaireCompliance/MatrixBounds.lean)):
   - `abs_phiWell_sub_le`: $`|\phi(\tau_1) - \phi(\tau_2)| \le 2\sqrt{2}\,\|\tau_1 - \tau_2\|`$ for all $\tau_1, \tau_2 \in \mathbb{S}^n$.
   - `complex_trace_sq_le_of_mul_vec_eq_zero`: for any complex symmetric matrix $M \in \mathbb{C}^{n\times n}$ and nonzero $k \in \mathbb{R}^n$ with $Mk = 0$, $|\mathop{\mathrm{tr}} M|^2 \le (n - 1)\sum_{i,j} |M_{ij}|^2$.
   - `interiorMinorant_le_twoPhaseIntegrand`: for $n \ge 2$, $\lambda < 1$, and $\tilde\tau \in \mathbb{S}^n$ satisfying $\frac{2(1-\lambda)}{2(n-1) + n(1-\lambda)}(\mathop{\mathrm{tr}}\tilde\tau)^2 \ge 1$,
     ```math
     \|\tilde\tau\|^2 + 2\langle\tilde\tau, \tau - \tilde\tau\rangle + \lambda\|\tau - \tilde\tau\|^2 + (1-\lambda)\!\left(\|\tau - \tilde\tau\|^2 - \frac{1}{n-1}(\mathop{\mathrm{tr}}(\tau - \tilde\tau))^2\right) \le F(\tau).
     ```
   - `collarMinorant_le_twoPhaseIntegrand`: for $n \ne 0$, $\varepsilon > 0$, and $`\|\tau_0\|^2 \ge \frac{2+\varepsilon}{2\varepsilon}`$,
     ```math
     \|\tau_0\|^2 + 2\langle\tau_0, \tau - \tau_0\rangle + (1-\varepsilon)\|\tau - \tau_0\|^2 \le F(\tau).
     ```
   - `interior_threshold_strict`, `paramR_pow_sub_one_lt`, `core_shift_drop`, `outer_shift_cost`: quantitative parameter inequalities for $t_n = \sqrt{\frac{3n-1}{2n^2}}$, $c_n = \frac{2}{3}t_n$, $\lambda_n = \frac{1}{4n}$, $\varepsilon_n = \frac{1}{8n}$, and $R_n = 1 + \frac{1}{4n^2}$.

3. **Murat–Tartar compensated compactness and relaxed envelope bounds** ([FourierBound.lean](../lean/AllaireCompliance/FourierBound.lean)):
   - `periodic_divFree_fourier_orth`: every $\mathbb{Z}^n$-periodic, $L^2_{\mathrm{loc}}$, distributionally divergence-free symmetric field $\eta$ satisfies $`\sum_j \widehat{\eta}_{ij}(k)\,k_j = 0`$ for all $k \in \mathbb{Z}^n$.
   - `periodic_divFree_murat_tartar`: for every $\eta \in \mathrm{PeriodicDivFreeZeroMean}(n)$,
     ```math
     \int_{(0,1)^n} (\mathop{\mathrm{tr}}\eta(y))^2\,dy \le (n - 1)\int_{(0,1)^n} \|\eta(y)\|^2\,dy.
     ```
   - `compact_divFree_murat_tartar`: for every $R > 0$ and every smooth $\zeta : \mathbb{R}^n \to \mathbb{S}^n$ compactly supported in $B_R(0)$ with $\mathop{\mathrm{div}}\zeta = 0$ in $B_R(0)$,
     ```math
     \int_{B_R(0)} (\mathop{\mathrm{tr}}\zeta(x))^2\,dx \le (n - 1)\int_{B_R(0)} \|\zeta(x)\|^2\,dx.
     ```
   - `symDivQuasiconvexEnvelope_sub_norm_sq_lipschitz`, `continuous_symDivQuasiconvexEnvelope`, `symDivQuasiconvexEnvelope_bounds`, `integrableOn_symDivQuasiconvexEnvelope`: for $n \ne 0$, $`|(Q_{\mathrm{div}}F(\tau_1) - \|\tau_1\|^2) - (Q_{\mathrm{div}}F(\tau_2) - \|\tau_2\|^2)| \le 2\sqrt{2}\,\|\tau_1 - \tau_2\|`$, $Q_{\mathrm{div}}F$ is continuous, $`\|\tau\|^2 - 1 \le Q_{\mathrm{div}}F(\tau) \le \|\tau\|^2`$, and $Q_{\mathrm{div}}F \circ \tau \in L^1(\Omega)$ whenever $\tau \in L^2(\Omega; \mathbb{S}^n)$ on a finite-measure set $\Omega$.
   - `interiorMinorant_le_QF`: under $n \ge 2$, $0 \le \lambda < 1$, and $\frac{2(1-\lambda)}{2(n-1) + n(1-\lambda)}(\mathop{\mathrm{tr}}\tilde\tau)^2 \ge 1$, the quadratic-minus-trace minorant `interiorMinorant n lam τtilde τ` bounds $Q_{\mathrm{div}}F(\tau)$ from below for all $\tau \in \mathbb{S}^n$.
   - `collarMinorant_le_QF`: under $n \ne 0$, $0 < \varepsilon \le 1$, and $`\|\tau_0\|^2 \ge \frac{2+\varepsilon}{2\varepsilon}`$, `collarMinorant eps τ₀ τ` bounds $Q_{\mathrm{div}}F(\tau)$ from below for all $\tau \in \mathbb{S}^n$.
