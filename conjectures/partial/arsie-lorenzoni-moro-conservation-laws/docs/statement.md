# Arsie–Lorenzoni–Moro conjecture on integrable conservation laws

Locked on 29 December 2026 before the Lean proof.

## Primary sources and exact statements

1. **Dispersive Arsie–Lorenzoni–Moro conjecture (Buryak–Rossi Conjecture 4.1).**
   [A. Buryak and P. Rossi, *Deformations of the Riemann hierarchy and the geometry of $\overline{\mathcal{M}}_{g,n}$*, International Mathematics Research Notices (IMRN) 2025, no. 20, rnaf315, §4.1, Conjecture 4.1, p. 18 (`arXiv:2504.02079`)](https://doi.org/10.1093/imrn/rnaf315), formulating Section 3 of [A. Arsie, P. Lorenzoni, and A. Moro, *On integrable conservation laws*, Proceedings of the Royal Society A 471 (2015), no. 2173, 20140124 (`arXiv:1401.1166`)](https://doi.org/10.1098/rspa.2014.0124).

   Let $\mathcal{A}_u = \mathbb{C}[[u]][u_x, u_{xx}, \ldots]$ and $\widehat{\mathcal{A}}_u = \mathcal{A}_u[[\varepsilon]]$, graded by $\deg(u_j) = j$, $\deg(u) = 0$, and $\deg(\varepsilon) = -1$, with $\widehat{\mathcal{A}}_{u; d} \subset \widehat{\mathcal{A}}_u$ the homogeneous subspace of degree $d \in \mathbb{Z}$. Consider a conservation-law deformation of the Riemann hierarchy
   $$
   \frac{\partial u}{\partial t_d} = \partial_x P_d, \qquad P_d = \frac{u^{d+1}}{(d+1)!} + O(\varepsilon) \in \widehat{\mathcal{A}}_{u; 0}, \qquad d \ge 0,
   $$
   meaning that the evolutionary operators $D_{\partial_x P_d}$ pairwise commute ($[D_{\partial_x P_{d_1}}, D_{\partial_x P_{d_2}}] = 0$ for all $d_1, d_2 \ge 0$), where the first flow $\frac{\partial}{\partial t_1}$ is in the Arsie–Lorenzoni–Moro normal form:
   $$
   P_1 = \frac{u^2}{2} + \varepsilon a(u) u_x + \sum_{k \ge 2} \varepsilon^k \sum_{\lambda \in \mathcal{P}_k,\, \lambda_i \ge 2} c_\lambda(u) u_\lambda, \qquad a(u), c_\lambda(u) \in \mathbb{C}[[u]].
   $$
   Suppose that $a(u) = 0$ and $c_2(u) \ne 0$. Then:
   - **(Part 1 — Evenness)** $c_\lambda(u) = 0$ for all partitions $\lambda$ with odd $|\lambda|$, and therefore the entire deformation is even ($P_d \in \mathcal{A}_u[[\varepsilon^2]]$ and $\partial_x P_d \in \mathcal{A}_u[[\varepsilon^2]]$ for all $d \ge 0$).
   - **(Part 2 — Uniqueness from even quasilinear invariants)** The deformation $\{P_d\}_{d \ge 0}$ is uniquely determined by the formal power series $c_2(u), c_4(u), c_6(u), \ldots$ (the coefficients of $\varepsilon^{2g} u_{(2g)}$ in $P_1$ for $g \ge 1$).

2. **Viscous Arsie–Lorenzoni–Moro conjectures (Arsie–Lorenzoni–Moro Conjectures 3.2 & 3.3).**
   [A. Arsie, P. Lorenzoni, and A. Moro, *On integrable conservation laws*, Proc. R. Soc. A 471 (2015), 20140124, §3.1, Conjectures 3.2 & 3.3](https://doi.org/10.1098/rspa.2014.0124), extending [A. Arsie, P. Lorenzoni, and A. Moro, *Integrable viscous conservation laws*, Nonlinearity 28 (2015), no. 6, 1859–1895 (`arXiv:1301.0950`)](https://doi.org/10.1088/0951-7715/28/6/1859).

   Consider a conservation-law deformation of the Riemann hierarchy $\{P_d\}_{d \ge 0}$ in normal form with nonzero viscous central invariant $a(u) \ne 0$. Then:
   - **(Conjecture 3.2 + full normal-form rigidity)** The entire normal-form deformation $\{P_d\}_{d \ge 0}$ (and in particular every quasilinear coefficient $c_k(u)$ of $P_1$) is uniquely determined by the single formal power series $a(u)$.
   - **(Conjecture 3.3 — Miura classification)** Two conservation-law deformations of the Riemann hierarchy with nonzero viscous central invariant are equivalent under a conservation-law Miura transformation $u \mapsto v = u + \partial_x f$ ($f \in \widehat{\mathcal{A}}_{u; -1}$) if and only if they have the same viscous central invariant $a(u)$.

## Why the problem remained open through December 2026

- Unlike Hamiltonian or bihamiltonian deformations of the Riemann hierarchy, general integrable conservation laws have **no Poisson operator, no variational structure ($L(P) \ne L(P)^\dagger$), no tau-function, and non-constant functional parameters $c_{2g}(u) \in \mathbb{C}[[u]]$ whose constant term $c_2(0)$ may vanish** (as occurs directly for the Camassa–Holm and Degasperis–Procesi equations, where $c_{2g}(u) = \gamma u$ has $c_2(0) = 0$).
- Arsie, Lorenzoni, and Moro verified the viscous case computationally up to $O(\varepsilon^6)$ and the dispersive case up to $O(\varepsilon^{12})$.
- Buryak and Rossi (*IMRN* 2025, Conjecture 4.1 & Conclusions) highlighted proving the ALM conjecture as a primary open problem in the theory of integrable PDEs and double ramification (DR) hierarchies.
- Buryak, Xu, and Yang (*Bihamiltonian tests for integrable systems associated to rank-1 F-CohFTs*, `arXiv:2601.13203v2`, 18 September 2026, §5, Corollary 5.2, Remark 5.4, Example 5.5) proved conditional results explicitly assuming the ALM conjecture for linear $c_{2g}(u) = \gamma u$.
- Hernández Iglesias (*A proof of the Hodge universality conjecture at nonzero dispersion*, `arXiv:2609.11469v1`, 10 September 2026) resolved only the constant-coefficient tau-symmetric Hamiltonian case (`Buryak–Rossi Conjecture 3.7(3)` with constant $a \ne 0$) using tau-symmetric Virasoro/Casimir identities unavailable for non-Hamiltonian conservation laws or variable $c_2(u)$ with $c_2(0) = 0$.

## What a complete resolution changes

- **F-CohFT DR universality at constant parameters:** Combined with Buryak–Rossi Theorem 4.4 (*IMRN* 2025), resolving Conjecture 4.1 establishes that every normal-form dispersive conservation-law deformation of the Riemann hierarchy with constant parameters $c_2 \ne 0, c_4, c_6, \ldots$ is the double ramification hierarchy of a rank-1 F-CohFT $\{R . c_{g, n+1}^{\mathrm{triv}, G}\}$ on $\overline{\mathcal{M}}_{g,n}$ (yielding Buryak–Rossi Theorem 4.7 for DLYZ Conjecture 3.7 Parts 1 & 3).
- **Camassa–Holm and Degasperis–Procesi moduli-space correspondence:** Combined with Buryak–Xu–Yang Corollary 5.2 & Example 5.5 (`arXiv:2601.13203v2`), resolving Conjecture 4.1 for arbitrary nonzero $c_2(u) \in \mathbb{C}[[u]]$ (including $c_2(0) = 0$) removes the conditional hypothesis in their Section 5 for the Camassa–Holm ($\gamma = 2/3$) and Degasperis–Procesi ($\gamma = 3/4$) conservation-law hierarchies.
- **1-Symmetry rigidity and Miura classification:** Combining 1-symmetry uniqueness under $\{P_1, P_2\}_{\mathrm{ALM}} = 0$ over any field $\mathbb{K}$ of characteristic zero with the formalized proofs of ALM Theorem 2.1, ALM Theorem 3.2, centralizer uniqueness, and formal Taylor-shift rescaling classifies conservation-law Miura equivalence classes in both the dispersive ($a = 0, c_2 \ne 0$) and viscous ($a \ne 0$) regimes.

## Proof strategy

1. **Formal Taylor-shift localization:** Embed $\mathbb{K}[[u]] \hookrightarrow \mathbb{L}[[w]]$ over the fraction field $\mathbb{L} = \mathrm{Frac}(\mathbb{K}[[t]])$ via $(\mathcal{T} f)(w) = f(t + w)$. For any $0 \ne c_2 \in \mathbb{K}[[u]]$ (even with $c_2(0) = 0$), $(\mathcal{T} c_2)(0) = c_2(t) \in \mathbb{L}^\times$ is invertible! Shifting $(P_1, P_2)$ by lower Riemann flows and rescaling $w_j \mapsto c_2(t) w_j$ reduces arbitrary variable-coefficient series with $c_2(u) \ne 0$ (resp. $a(u) \ne 0$) to normalized leading constant $c_2(0) = 1$ (resp. $a(0) = 1$) over the characteristic-zero field $\mathbb{L}$ without square roots.
2. **Excess-weight filtration and $\partial_u$-descent:** Filter by excess KdV weight $\mu = k + 2m + 2r - 2(p + 1)$ (resp. excess Burgers weight $\mu = k + m + r - (p + 1)$). At the minimal nonzero discrepancy weight $\mu \ge 1$ between two commuting pairs sharing $(c_{2g}(u))_{g \ge 1}$ (resp. $a(u)$), the discrepancy $(F, G)$ lies in the linearized KdV (resp. Burgers) pair kernel $\{P_1^{(0)}, G\}_{\mathrm{ALM}} + \{F, P_2^{(0)}\}_{\mathrm{ALM}} = 0$. Iterated $\partial_w$-descent $(F, G) \mapsto (\partial_w F, \partial_w G - F)$ eliminates polynomial $w$-dependence and reduces to a derivative-only pair $(F_0, \widetilde{G}_0) \in \mathbb{L}[w_1, w_2, \ldots]^2$.
3. **Symmetric momentum symbols and adjoint gauge elimination:** Pass to symmetric polynomials divisible by $e_l(\xi_1, \ldots, \xi_l)$ at each derivative length $l$. Eliminate lengths $l = 1, 2, 3$ (using the explicit $(t, -t, s)$ first-order PDE obstruction identity at $l = 2$ for KdV and $[u_1]$-projection `(K-KEY)`/`(B-KEY)` identities), then eliminate all higher lengths $l \ge 4$ (KdV) and $l \ge 3$ (Burgers) using UFD irreducibility and coprimality of $A_{3,l} = \frac{1}{3}(e_1^3 - p_3)$ with $e_1^5 - p_5$ (resp. $e_2$ with $e_1 e_2 - e_3$). Normal-form $u_1$-independence ($\partial_{u_1} F_0 = 0$) plus triangularity of $\Delta = \{\frac{1}{2} u^2, \cdot\}_{\mathrm{ALM}}$ kills the residual pure gauge, forcing $(F, G) = (0, 0)$.
4. **Parity involution:** Applying uniqueness to the $\varepsilon$-negated pair $(P_1(-\varepsilon), P_2(-\varepsilon))$ (which preserves $a = 0$ and all even invariants $c_{2g}(u)$) forces $P_1(-\varepsilon) = P_1(\varepsilon)$ and $P_d(-\varepsilon) = P_d(\varepsilon)$ for all $d \ge 0$.
