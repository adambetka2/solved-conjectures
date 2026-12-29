# Digitization with charged matter

**Status.** Partial Lean formalization verified under [`Digitization`](../lean/Digitization.lean) and type-locked in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean) (target `weak-coupling-digitization`, 14 theorem roots for this note). See [Lean formalization and scope](#lean-formalization-and-scope) below for the exact theorem list, scope breakdown, and unformalized bridges and external circuit primitives. The core results and gate primitives are specified in [weak-coupling digitization](weak_coupling_digitization.md). We distinguish a genuine matrix-valued fixed-length Higgs rotor model from the staggered-fermion model, and state exactly where the volume-independent argument fails for the latter.

## 1. Fixed-length non-Abelian Higgs Hamiltonian

The model is the fixed-length gauge-group-valued Higgs Hamiltonian of Kan et al. [1, Appendix A, equations 15–19] at zero theta. At a spatial site let $\Phi_x\in SU(N)$ and on an oriented link $U_{xy}\in SU(N)$. The gauge action is $\Phi_x\mapsto h_x\Phi_x$ and $U_{xy}\mapsto h_xU_{xy}h_y^{-1}$ (up to inversion of the site-variable convention in [1]). After multiplying the physical Hamiltonian by the lattice spacing, and absorbing fixed normalizations, the compact scalar-wavefunction model is
$$
 H=g^2\sum_e K_e +g^{-2}\sum_p V_p
   +\frac{\gamma}{J}\sum_x K_x
   +J\sum_{e=xy}V_e^{\mathrm H},
 \qquad
 V_e^{\mathrm H}=1-\frac1N\operatorname{Re}\operatorname{tr}(\Phi_x^*U_{xy}\Phi_y).
$$
Here $K_x$ is a positive site Casimir, $\gamma>0$ is fixed, and $J>0$ is the dimensionless stiffness (the reciprocal relation follows from [1, equation 19], with $J$ proportional to $\kappa a^{D-1}$). The physical space is the common fixed space under the vertex gauges. Since all variables are compact group coordinates and the potential is bounded at each fixed $g,J$ on a finite lattice, the same positivity-improving argument as for the pure gauge Hamiltonian puts the true unrestricted ground in the physical space.

For fixed $N,D,\gamma,C_0$, the following proof gives a coupling-efficient evolution and local readout theorem uniformly over
$$
 0<J\leq C_0g^{-2},\qquad 0<g\leq1.
$$
Write $M$ for the total number of site and link factors and $\Pi_E$ for the true physical vacuum-relative window. At fixed width $E$, lattice time and tolerance, the global gate count is near-linear in lattice spacetime volume up to polylogarithms, with polylogarithmic dependence on $1/g+J+J^{-1}$. In the local prediction criterion the causal region has size independent of both couplings and the ambient volume, with the supplied initial local state. This uses two different interaction pictures, depending on stiffness.

### 1.1 Stiffness $J\geq1$

Write $T_i=k_i K_i$, with $k_e=g^2$ on links and $k_x=\gamma/J$ on sites. Freeze any subset of factors, using the product of independent central packets of width $g$ on a link and width $cJ^{-1/2}$ at a site. Each kinetic restoration costs a constant. Each frozen factor occurs once in each incident trace. Its packet averages the trace by the corresponding scalar $\lambda_i$, with $1-\lambda_i$ bounded by the squared width. Thus the magnetic restoration costs $O(g^{-2}g^2)$ per frozen incident link, and Higgs restoration costs $O(Jg^2)$ per frozen incident link and $O(J/J)$ per frozen incident site. All are bounded in the stated coupling range. The packet ground-energy comparison yields
$$
 \sum_{i\in S}T_i\leq H-E_0+C|S|.
$$
The joint weight argument applies using
$$
 \phi_i(j)=\alpha k_i^{-1}F(k_i j)
$$
with $F$ as in the companion note. Both interactions shift each affected Casimir shell by a bounded amount. The relative double commutator is at most $C\alpha^2\sum_{i\in p}k_i^2(j_i+C)^2$ for a term with support $p$. Every plaquette or bond coefficient $J_p$ satisfies $J_p k_i\leq C$ for each affected factor: on a Wilson plaquette it is $g^{-2}g^2$, on a Higgs bond it is either $Jg^2\leq C_0$ or $J(\gamma/J)=\gamma$. Absorb the double commutator into the simultaneous kinetic form inequality as before. This gives
$$
 \left\|\exp\left(\sum_{i\in S}\phi_i(j_i)\right)\Pi_E\right\|
 \leq C\exp(C(E+|S|))
$$
uniformly in volume and the two couplings. In particular the excess kinetic tail at threshold $R^2$ is at least exponentially decreasing in $R$ uniformly, since all $k_i$ are bounded above in this regime. One can choose a cap $R=C(1+E+\log((2+M)(2+T)/\epsilon))$ for the global evolution, paying the true-state Duhamel error.

All Wilson and Higgs multipliers commute, even on overlapping factors. Consequently capping both kinds of Casimir, keeping all multipliers intact, and deleting only exterior kinetics gives exactly the local comparison argument in the companion note on the incidence graph of plaquettes and Higgs bonds. The locality error uses true kinetic moments from the uniform tail, not a cutoff-state premise. For the global algorithm, use the same exact $SU(N)$ sampling transform for both site and link factors. Wilson and Higgs phases are diagonal trace arithmetic. The bounded residual is a sum of local transformed Casimir caps, and dressing it by the fast diagonal potentials enlarges each support only by the incident terms. The bandwidth buffer uses that each product trace changes a highest-weight label by at most one on any factor. The hard-wall/Taylor comparison, the full-grid operator norm error and the time-dependent spatial decomposition then give the claimed gate scaling, with local normalization $O(R^2)$ and only logarithmic dependence on the large diagonal coefficients. The exact compact and hard-wall evolutions respect the gauge action, and the decoded circuit approximates them with bounded leakage.

### 1.2 Stiffness $J\leq1$

In this regime one must not simply reuse an exponential estimate in the scaled site kinetic radius. Site excitation energies grow like $J^{-1}$, and their virtual amplitudes need not be exponentially small in that scale. Instead keep the large site kinetic term as a fast diagonal operator in the electric basis.

The link packet comparison and weighted argument remain valid, since the incident Higgs coupling is bounded. For a selected site, remove its kinetic energy and the nonnegative incident Higgs bond deficits. The remainder acts trivially on that site. Tensor a near-minimizing vector for it with the normalized constant site wavefunction; restoring bonds costs at most $2J$ times the degree and there is no site kinetic cost. The unrestricted ground is physical here, so
$$
 T_x=(\gamma/J) K_x\leq H-E_0+C J .
$$
For the initial product site cutoff, Markov and the Casimir lower estimate $c(\lambda)\geq c_N\lambda_1^2$ give
$$
 \|\mathbf1_{\lambda_1>b_0}\Pi_E\|^2
    \leq \frac{C_N J(E+CJ)}{\gamma b_0^2}.
$$
A polynomial band in $M,E,\epsilon^{-1}$ suffices without inverse $J$ dependence. The initial link cutoff and capped-link Duhamel comparison use the previous sharp link tails.

Use an interaction picture of the exact site kinetic term to compare the untruncated compact, hard-wall and sampled models by bandwidth buffer. The site phases preserve all shells and the remaining interactions are bounded, with shell increments at most one; a Dyson buffer of width $O(TM(g^{-2}+R^2+J)+\log(1/\epsilon))$ is sufficient, independent of the site kinetic norm. This avoids a cutoff chosen in terms of its own high kinetic energy.

On the full sampled link register and electric-label site register, the fast Hamiltonian is
$$
 A_{\rm fast}=D_{B,\rm links}
              +\sum_x (\gamma/J) K_{x,b},
$$
where $K_{x,b}$ is the diagonal site Casimir restricted to band $b$. These terms commute. A Higgs bond is an operator-valued multiplication on the link grid address, with the two site multiplication variables compressed spectrally. Its norm is at most $2J$. The exact quadrature and polynomial block encoding of Schmidhuber–Harrow [2, Lemma 4.10 and Proposition 7.10] apply to the two site variables, controlled on the link grid address. No link grid projection is used in this bond. In the bandwidth buffer, the finite action agrees exactly with compact multiplication. The link caps are the tensor-local transformed operators on full sampled registers as before.

A dressed Higgs interaction remains within its three incident factors because it is diagonal over link addresses and commutes with the fast magnetic phase; the site kinetic part is onsite. A dressed link cap sees only the incident plaquettes. Hence the residual is a bounded local interaction with local norm $O(R^2+1)$ for $J\leq1$. Use the same spatial decomposition and interaction-picture block simulator. Fast site Casimir arithmetic requires $O(\log(2+J^{-1}b^2T/\epsilon))$ bits, not proportionally more evolution steps. This proves the claimed coupling dependence even as the reciprocal site coefficient diverges.

For the local prediction theorem leave both the actual original magnetic multipliers and all site kinetic terms as fast terms on the whole lattice. In the comparison Hamiltonian keep capped link and bounded Higgs terms inside the active region. Dressed terms have fixed support enlargement as above. The exterior differences are deleted link kinetics, whose norms on the true state are controlled by the sharp link tail, and bounded exterior Higgs terms. Subtract the smaller supported comparison observable for exterior terms meeting the larger support, as in the pure local proof. Other exterior terms commute strongly. The weak Duhamel identity still holds: the true spectral-window vectors are smooth and in both operator domains; differentiate the comparison-propagated vector and then the bounded expectation, rather than requiring the observable to preserve the unbounded site kinetic domain. The causal radius is again independent of ambient volume and the couplings.

### 1.3 Matter readout

A gauge-invariant measurable bond is $W_{xy}=\operatorname{Re}\operatorname{tr}(\Phi_x^*U_{xy}\Phi_y)/N$. It is a bounded multiplier directly evaluated on the grid (or by the mixed block encoding in the small-$J$ regime). The potential commutes with it. For fixed $J>0$, kinetic product rules and the local kinetic form inequalities give
$$
 \|(H-E_0+1)W_{xy}\Pi_E\|\leq C_{E,J,N}.
$$
For $J\geq1$ the site kinetic coefficient is bounded, so the constant is uniform in the stated coupling range. The bound is not asserted uniformly at $J\downarrow0$ for an unscaled bond insertion. Projecting the inserted vector to a larger physical window of width $E'$ thus incurs tail $O((1+E')^{-1})$. The local comparison bound also controls matrix elements on the common enlarged window by polarization, so the two-time correlation and Wilson/bond cross response can be approximated using the supplied joint initial marginal and the finite comparison dynamics. The cutoff circuit errors apply to mixed or reference-entangled inputs as well. These are prediction guarantees at finite lattice time, not results about actual screening, phase transitions, or a continuum Higgs mass.

## 2. Staggered fermions: a fixed-volume result and the unresolved volume loss

Consider the genuine compact staggered-fermion Hamiltonian of [2, equation 7.8],
$$
 H=H_g\otimes I+F ,
$$
where $F$ is the self-adjoint sum of bounded hopping and mass terms on local fermion Fock spaces, in lattice units with fixed number of flavors, color group, and bounded dimensionless mass and hopping coefficient. Let $B_F=\|F\|\leq C M$. The physical bottom $E_{\rm phys}$ is defined in the exact gauge-invariant space; one may restrict a conserved particle-number sector admitting a product of on-site color-singlet Fock states (for instance the usual empty/full color blocks at a staggered reference filling).

Full positivity improvement is not available for a general fermion matrix-valued potential. We do **not** identify the unrestricted fermion ground with the physical ground. Instead the true pure gauge vacuum $\Omega_g$ is gauge invariant and an admissible color-singlet matter product $\varphi$ makes $\Omega_g\otimes\varphi$ an admissible trial. If $E_g$ is the pure gauge bottom, the trial and the operator lower bound give
$$
 E_g-B_F\leq E_{\rm phys}\leq E_g+B_F.
$$
The pure gauge multi-link inequality on the tensor product then yields
$$
 \sum_{e\in S}T_e\leq H-E_{\rm phys}+C|S|+2B_F.
 \tag{1}
$$
This avoids the unjustified replacement of the physical bottom by the unrestricted fermionic bottom, but loses a volume factor. Matrix-valued hopping has bounded local norm and shifts a link shell by at most the fixed defining/dual amount. Mass commutes with the link weights. The weighted shell comparison therefore applies within the exact physical and particle-number sector, with prefactor $\exp(C(E+B_F+|S|))$ instead of $\exp(C(E+|S|))$.

At fixed finite $M$ put $\mathcal A_f=1+E+B_F+\log((2+M)(2+T)/\epsilon)$. Choose the electric cap $R=C(\sqrt{\mathcal A_f}+g\mathcal A_f)$ and true initial product spectral width $b_0=C(g^{-1}\sqrt{\mathcal A_f}+\mathcal A_f)$. The cap and input projection errors follow from weighted tails on the physical window, without a gap. Use the full link sampling grid and bandwidth buffer of the companion note, adding the bounded mass and hopping magnitudes to the Taylor norm bound. Hopping is diagonal on link sample addresses with an operator on the endpoint fermions; its block encoding is supplied by [2, Corollary 7.11(b)], using a link-address-controlled color rotation and a local hopping operator. For fermion locality use the even local algebra or the auxiliary Majorana code of [2, Appendix E.2]. The original plaquette scalar diagonal commutes with all matter hopping and mass terms. Consequently only the bounded caps and bounded matter terms remain in the magnetic interaction picture, and the spatial block simulation gives
$$
 G\leq C_N M(1+T(1+R^2))\operatorname{poly}
 \left(\log\frac{(2+M)(2+T)(2+E)(2+g^{-1})}{\epsilon}\right).
$$
This yields polylogarithmic inverse-coupling dependence at fixed volume for genuine physical low-energy input of the fermionic model. It is not a near-linear volume theorem: in the regime $g^2\mathcal A_f\leq1$, the above bound is roughly quadratic in $M$ at fixed window. At large volume the existing general-band algorithm [2] can have a smaller bound. The decisive missing estimate is to remove $2B_F$ from (1), or obtain an equally strong genuine local physical-window concentration directly. The pure scalar packet trial cannot simply be transplanted into the fermionic gauge-constrained space. In particular a frozen-link trial need not be physical, and matrix-valued bounded hopping does not on its own establish positivity of the full ground state. We make no volume-uniform fermionic causal prediction claim.

## Scope of the physical limit

On any specified sequence of lattices with independent reference continuum predictions, a dimensionful time $t_{\rm phys}$ becomes lattice time $T=t_{\rm phys}/a$ and excitation width $E=a E_{\rm phys}$ in these conventions. In fixed physical volume $M=O(a^{-D})$. For pure gauge or the fixed-length model satisfying its stiffness constraints, and inverse couplings at most polynomial in $a^{-1}$, the global gate bound above gives at most $a^{-(D+1)}$ times polylogarithmic factors for polynomially decaying simulation tolerance. For lattice readouts of polynomially growing norm, further decrease the norm tolerance to compensate. If the exact lattice predictions converge independently, the simulator converges to the same values. This is a digitization error statement along a specified reference sequence. It does not construct an interacting continuum theory or prove a finite physical causal radius, prepare the states, or establish that a finite simulation reproduces our universe.

## Lean formalization and scope

Part of the `Digitization` library ([`Digitization.lean`](../lean/Digitization.lean), [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean), target `weak-coupling-digitization`). For this note (14 theorem roots):

- **Concrete $SU(N)^{V+M}$ theorems (3):**
  - [`ChargedMatter.lean`](../lean/Digitization/ChargedMatter.lean): `higgs_physCoreBottom_eq_coreBottom` (equates infima over real `SmoothCoreState` on `HiggsLattice`), `higgs_simultaneous_freezing_large_J` (uniform over $0 < g \le 1$, $\gamma > 0$, $1 \le J \le C_0 g^{-2}$), `higgs_site_deletion_concrete` (uniform over $g, \gamma, J > 0$).
- **Abstract finite-shell / bounded-operator theorems (8):**
  - [`ChargedMatter.lean`](../lean/Digitization/ChargedMatter.lean): `HiggsShellSystem.agmon_uniform_bound`, `higgs_site_deletion_small_J` (abstract operator rearrangement paired with the concrete `higgs_site_deletion_concrete`), `higgs_site_markov_band_bound`, `higgs_small_J_dyson_buffer`, `higgs_bond_insertion_readout`.
  - [`StaggeredFermions.lean`](../lean/Digitization/StaggeredFermions.lean): `staggered_phys_bottom_bounds`, `staggered_simultaneous_freezing`, `staggered_agmon_uniform_bound` (specialization of `ShellSystem.agmon_uniform_bound` with window shifted by $2 B_F$).
- **Parameter / scaling-algebra theorems (3):**
  - [`StaggeredFermions.lean`](../lean/Digitization/StaggeredFermions.lean): `staggered_fixed_volume_gate_bound`, `physical_limit_gate_scaling`, `physical_limit_readout_convergence`.

**Unformalized bridges and external hypotheses.** The following remain paper-level or explicit hypotheses: density of `SmoothCoreState` in `MultiLinkState`/$H^1$ and heat-kernel ground positivity on `HiggsLattice`, Peter–Weyl instantiation of `HiggsShellSystem` on $L^2(SU(N)^{V+M})$, operator-level Casimir lower bound $K_x \ge \lambda_1^2/2$ and bond commutator bound $[H, W_{xy}]$ feeding `higgs_site_markov_band_bound` and `higgs_bond_insertion_readout`, concrete construction of the staggered-fermion Hamiltonian $H_g \otimes I + F$ on gauge $\otimes$ Fock space with color-singlet trial state $\Omega_g \otimes \varphi$, and the external circuit/block-encoding primitives of Schmidhuber–Harrow [2], Tong et al. / Rhodes et al. [3], Low–Wiebe, and HHKL feeding `staggered_fixed_volume_gate_bound` and `physical_limit_gate_scaling`.

See [weak-coupling digitization](weak_coupling_digitization.md#lean-formalization-and-scope) for build, axiom, and kernel-check commands.

**Research note.** Adam Betka directed the research; OpenAI ChatGPT (Grace) developed and drafted the paper-level arguments; the partial Lean formalization under [`yang-mills/quantum/lean/Digitization/`](../lean/Digitization/) verifies the 14 theorem statements listed above and locked in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean).

## References

[1] A. Kan et al., *3+1D theta-term on the lattice from the Hamiltonian perspective*, [arXiv:2111.02238v2](https://arxiv.org/html/2111.02238v2#A1), Appendix A. The fixed-length model is derived there. An Abelian case was studied by González-Cuadra, Zohar and Cirac, [New J. Phys. 19, 063038 (2017)](https://doi.org/10.1088/1367-2630/aa6f37).

[2] A. Schmidhuber and A. Harrow, *Quantum Fourier transforms over unitary groups*, [arXiv:2612.37677v1](https://arxiv.org/html/2612.37677v1), §7.2 and Appendix E.2.

[3] Y. Tong et al., [Quantum 6, 816 (2022)](https://arxiv.org/abs/2110.06942), and Rhodes et al., [PRX Quantum 5, 040347 (2024)](https://doi.org/10.1103/PRXQuantum.5.040347), establish general rigorous gauge/fermionic simulation methods. The distinction in this note is the weak-coupling cap for actual physical-window states and the alternating fast pictures in the compact charged-rotor model, not invention of the model or general simulation algorithms. No publication priority is asserted.
