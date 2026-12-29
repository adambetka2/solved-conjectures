# Source alignment audit for `ConservationLaws.Statement`

Quantifier-by-quantifier audit of [`ConservationLaws/Statement.lean`](../lean/ConservationLaws/Statement.lean) against the primary sources:

1. A. Buryak and P. Rossi, *Deformations of the Riemann hierarchy and the geometry of $\overline{\mathcal{M}}_{g,n}$*, International Mathematics Research Notices (IMRN) **2025**, no. 20, rnaf315 (`arXiv:2504.02079`), §4.1, Conjecture 4.1, p. 18.
2. A. Arsie, P. Lorenzoni, and A. Moro, *On integrable conservation laws*, Proceedings of the Royal Society A **471** (2015), no. 2173, 20140124 (`arXiv:1401.1166`), §2 (Theorem 2.1) and §3.1 (Conjectures 3.2 & 3.3).
3. A. Arsie, P. Lorenzoni, and A. Moro, *Integrable viscous conservation laws*, Nonlinearity **28** (2015), no. 6, 1859–1895 (`arXiv:1301.0950`), §2–3 (Proposition 2.1, Theorem 3.2).

## Object-by-object comparison

| Mathematical object in primary sources | Lean definition in `Statement.lean` | Audit check |
| :--- | :--- | :--- |
| $\mathbb{K}[[u]]$, $\mathbb{K} = \mathbb{C}$ | `CoeffSeries K := PowerSeries K` | Exact formal power series ring over `K` (`ℂ` in `ArsieLorenzoniMoroConjecture` and `ViscousArsieLorenzoniMoroConjecture`). |
| $\mathcal{A}_u = \mathbb{K}[[u]][u_x, u_{xx}, \ldots]$ | `JetPoly K := MvPolynomial PNat (CoeffSeries K)` | Polynomials in $u_j = X_j$ ($j \in \mathbb{N}_+$) with coefficients in $\mathbb{K}[[u]]$. |
| $\widehat{\mathcal{A}}_u = \mathcal{A}_u[[\varepsilon]]$ | `FormalJetSeries K := PowerSeries (JetPoly K)` | Formal power series in $\varepsilon$ over $\mathcal{A}_u$. |
| $\deg(u_j) = j$, $\deg(u) = 0$, $\deg(\varepsilon) = -1$; $\widehat{\mathcal{A}}_{u; d}$ | `diffWeight`, `IsHomogeneousWeight`, `IsHomogeneousDeg d P` | Every monomial $s \in \mathrm{supp}([ \varepsilon^k ] P)$ satisfies $\sum_{j \ge 1} j\, s(j) - k = d$; equivalence with weight-$k$ coefficients proved in `StatementAudit.isHomogeneousDeg_zero_iff`. |
| $\partial_x = \sum_{s \ge 0} u_{s+1} \frac{\partial}{\partial u_s}$ | `totalDeriv`, `totalDerivSeries` | Derivation $u_1 \partial_u + \sum_{j \ge 1} u_{j+1} \frac{\partial}{\partial u_j}$ extended coefficientwise in $\varepsilon$. |
| $D_Q = \sum_{s \ge 0} (\partial_x^s Q) \frac{\partial}{\partial u_s}$ and $[D_{Q_1}, D_{Q_2}] = 0$ | `evolDerivJet`, `evolDeriv`, `FlowsCommute` | Pairwise commutation $\forall R \in \widehat{\mathcal{A}}_u,\; D_{Q_1}(D_{Q_2} R) = D_{Q_2}(D_{Q_1} R)$. |
| $P_d = \frac{u^{d+1}}{(d+1)!} + O(\varepsilon) \in \widehat{\mathcal{A}}_{u; 0}$, $d \ge 0$, $[D_{\partial_x P_{d_1}}, D_{\partial_x P_{d_2}}] = 0$ | `riemannCurrent K d`, `IsRiemannConservationDeformation P` | Matches $\partial_x (u^{d+1}/(d+1)!) = (u^d/d!) u_x$ (`StatementAudit.isRiemannDeformation_of_conservation`). |
| Normal form $P_1 = \frac{u^2}{2} + \varepsilon a(u) u_x + \sum_{k \ge 2} \varepsilon^k \sum_{\lambda \in \mathcal{P}_k,\, \lambda_i \ge 2} c_\lambda(u) u_\lambda$ | `IsInNormalForm P₁` | Equivalence between $\frac{\partial}{\partial u_1}[\varepsilon^k]P_1 = 0$ ($k \ge 2$) and support restricted to partitions with parts $\lambda_i \ge 2$ ($s(1) = 0$) proved in `StatementAudit.isInNormalForm_iff_support`. |
| $a(u)$, $c_k(u)$, $c_{2g}(u)$ | `viscousCoeff`, `quasilinearCoeff`, `evenQuasilinearCoeff` | Coefficient of $\varepsilon u_1$ ($k = 1$), $\varepsilon^k u_k$ ($k \ge 1$), and $\varepsilon^{2g} u_{2g}$ ($g \ge 1$) in $P_1$. |
| Conservation-law Miura transformation $u \mapsto \tilde{u} = u + \partial_x f$, $f \in \widehat{\mathcal{A}}_{u; -1}$ | `jetSubst`, `MiuraTransformsFlow`, `ConservationMiuraEquivalent`, `HierarchyConservationMiuraEquivalent` | Exact Taylor-expanded substitution $\tilde{u}_j = u_j + \partial_x^{j+1} f$ intertwining $D_{\partial_x P_d}$ and $D_{\partial_x Q_d}$ (`MiuraNormalForm.miuraTransformsFlow_intertwines`) and equivalent to $\mathcal{M}_{\partial_x f}(Q_d) = P_d + D_{\partial_x P_d}(f)$ (`MiuraNormalForm.miuraTransformsFlow_totalDerivSeries_iff`). |
| Buryak–Rossi Conjecture 4.1 (Part 1 & Part 2) | `ArsieLorenzoniMoroPart1Over`, `ArsieLorenzoniMoroPart2Over`, `ArsieLorenzoniMoroConjecture` | Quantifiers, hypotheses ($a(u) = 0$, $c_2(u) \ne 0$, normal form of $P_1$), and conclusions ($c_\lambda(u) = 0$ for odd $|\lambda|$, $P_d, \partial_x P_d \in \mathcal{A}_u[[\varepsilon^2]]$, and uniqueness of $\{P_d\}_{d \ge 0}$ from $\{c_{2g}(u)\}_{g \ge 1}$) match Conjecture 4.1 verbatim. |
| ALM Conjectures 3.2 & 3.3 | `ViscousQuasilinearConjectureOver`, `ViscousMiuraConjectureOver`, `ViscousArsieLorenzoniMoroConjecture` | Quantifiers, hypotheses ($a(u) \ne 0$), normal-form uniqueness from $a(u)$, and conservation-law Miura equivalence iff equality of $a(u)$ match §3.1 of `arXiv:1401.1166`. |
