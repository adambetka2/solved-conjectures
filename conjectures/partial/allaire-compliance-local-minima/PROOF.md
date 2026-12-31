# Local vs. global minimizers in relaxed two-phase elastic compliance (partial)

G. Allaire (*Shape Optimization by the Homogenization Method*, Applied Mathematical Sciences 146, Springer, 2002, Ch. 4, Theorem 4.1.15, Eqs. (4.43)–(4.46), Remark 4.1.18, p. 286; listed as AIM Problem #603, `MColbrook/AIM/problems/603-no-suboptimal-local-minima-in-relaxed-two-phase-elastic-compliance.md`) asks whether every local minimizer of the relaxed two-phase compliance functional is automatically a global minimizer.

**Partial result.** The estimates below give lower bounds for the relaxed energy. The existence of a nonglobal local minimizer remains open here.

## Formalized results

Fix $n \ge 2$, $\mathbb{S}^n = \operatorname{SymMat}(n)$ equipped with the Frobenius inner product $\langle A, B \rangle = \sum_{i,j} A_{ij} B_{ij}$, and the isotropic two-phase compliance parameters
$$\mu_A = \frac{1}{6} < \frac{1}{2} = \mu_B, \qquad \kappa_A(n) = \frac{1}{3n} < \frac{1}{n} = \kappa_B(n), \qquad \ell = -1,$$
for which the two-phase compliance integrand simplifies to
$$F(\tau) = \min\bigl(3\|\tau\|^2 - 1,\; \|\tau\|^2\bigr) = \|\tau\|^2 + \phi(\tau), \qquad \phi(\tau) = \min\bigl(2\|\tau\|^2 - 1,\; 0\bigr).$$

The [Fourier estimates](lean/AllaireCompliance/FourierBound.lean) yield the following bounds.

- `periodic_divFree_fourier_orth`: every $\mathbb{Z}^n$-periodic, $L^2_{\mathrm{loc}}$, distributionally divergence-free symmetric field $\eta$ satisfies $\sum_j \widehat{\eta}_{ij}(k)\,k_j = 0$ for all $k \in \mathbb{Z}^n$.
- `periodic_divFree_murat_tartar`: for every $\eta \in \mathrm{PeriodicDivFreeZeroMean}(n)$,
  $$\int_{(0,1)^n} (\operatorname{tr}\eta(y))^2\,dy \le (n - 1)\int_{(0,1)^n} \|\eta(y)\|^2\,dy.$$
- `compact_divFree_murat_tartar`: for every $R > 0$ and every smooth $\zeta : \mathbb{R}^n \to \mathbb{S}^n$ compactly supported in $B_R(0)$ with $\operatorname{div}\zeta = 0$ in $B_R(0)$,
  $$\int_{B_R(0)} (\operatorname{tr}\zeta(x))^2\,dx \le (n - 1)\int_{B_R(0)} \|\zeta(x)\|^2\,dx.$$
- `symDivQuasiconvexEnvelope_sub_norm_sq_lipschitz`, `continuous_symDivQuasiconvexEnvelope`, `symDivQuasiconvexEnvelope_bounds`, `integrableOn_symDivQuasiconvexEnvelope`: for $n \ne 0$, $|(Q_{\mathrm{div}}F(\tau_1) - \|\tau_1\|^2) - (Q_{\mathrm{div}}F(\tau_2) - \|\tau_2\|^2)| \le 2\sqrt{2}\,\|\tau_1 - \tau_2\|$, $Q_{\mathrm{div}}F$ is continuous, $\|\tau\|^2 - 1 \le Q_{\mathrm{div}}F(\tau) \le \|\tau\|^2$, and $Q_{\mathrm{div}}F \circ \tau \in L^1(\Omega)$ whenever $\tau \in L^2(\Omega; \mathbb{S}^n)$ on a finite-measure set $\Omega$.
- `interiorMinorant_le_QF`: under $n \ge 2$, $0 \le \lambda < 1$, and $\frac{2(1-\lambda)}{2(n-1) + n(1-\lambda)}(\operatorname{tr}\tilde\tau)^2 \ge 1$, the quadratic-minus-trace minorant `interiorMinorant n lam τtilde τ` bounds $Q_{\mathrm{div}}F(\tau)$ from below for all $\tau \in \mathbb{S}^n$.

## Open step

The argument still needs a radial background stress and a bound on the harmonic part of divergence-free perturbations. The comparison estimates alone do not produce a local minimizer with a lower-energy competitor.

The proposed construction below is unverified. The [parameters and comparison estimates](https://github.com/adambetka2/solved-conjectures/blob/f7e3ef9c0e13d92c9d074ee013f5521a34c02194/conjectures/partial/allaire-compliance-local-minima/PROOF.md#formalized-results) fix the notation.

1. **Orthogonal decomposition and harmonic trace bound:** decompose any $\eta \in L^2(B_{R_n}(0); \mathbb{S}^n)$ with $\operatorname{div}\eta = 0$ orthogonally as $\eta = \eta_{\mathrm{harm}} + \eta_0$ relative to the $L^2$-closure $V_0$ of smooth compactly supported divergence-free fields in $B_{R_n}(0)$, extend `compact_divFree_murat_tartar` to $V_0$, show $\Delta(\operatorname{tr}\eta_{\mathrm{harm}}) = 0$ distributionally in $B_{R_n}(0)$, and derive an interior $L^2 \to L^\infty(B_{r_1}(0))$ bound on $\operatorname{tr}\eta_{\mathrm{harm}}$.
2. **Radial background stress field:** construct a $C^2$ radial displacement $u_0$ vanishing on $\partial B_{R_n}(0)$ with stress $\tau_0 = e(u_0)$ equal to $t_n I_n$ on $B_1(0)$, satisfying $\operatorname{tr}\tau_0 \ge n t_n$ on $B_{r_1}(0)$, $\|\tau_0\|^2 \ge \frac{2+\varepsilon_n}{2\varepsilon_n}$ on $B_{R_n}(0) \setminus B_{r_1}(0)$, $f = -\operatorname{div}\tau_0 \in L^2(B_{R_n}(0); \mathbb{R}^n)$, and $\int_{B_{R_n}(0)} \langle\tau_0, \eta\rangle = 0$ for all divergence-free $\eta \in L^2(B_{R_n}(0); \mathbb{S}^n)$.
3. **Final assembly:** combine steps 1–2 with `interiorMinorant_le_QF` and `collarMinorant_le_QF` to prove strong-$L^2$ local minimality of $\tau_0$, and combine `core_shift_drop`, `outer_shift_cost`, and `paramR_pow_sub_one_lt` with the constant shift $\tau_1 = \tau_0 - c_n I_n$ to prove $\mathcal{I}_{-1}(\tau_1) < \mathcal{I}_{-1}(\tau_0)$.

## Verification

Run `lake build AllaireCompliance`. Import `AllaireCompliance` and run `#print axioms AllaireCompliance.interiorMinorant_le_QF` and `#print axioms AllaireCompliance.collarMinorant_le_QF`. See the [statement](lean/AllaireCompliance/Statement.lean) and [matrix estimates](lean/AllaireCompliance/MatrixBounds.lean).
