# Physical QCD energy transfer

**Analytical result; not Lean-verified.** For the actual gauge–fermion Hamiltonian of [QCD capacity](qcd_capacity.md), scalar gauge-invariant interventions admit a uniform ground-relative energy estimate for every finite-mean-energy input. This extends the ground-state heat-trace gradient observation in [PR #50](https://github.com/adambetka2/solved-conjectures/pull/50) to an arbitrary-state work bound with dynamical fermions. It does not assert that the chosen intervention has a nonzero continuum response.

## A relative work inequality

Let $A=H-E_0\ge0$, $H=\kappa\sum C_e+V(U)$, where $V(U)$ includes any gauge-covariant Fock-valued multiplication operator and magnetic terms. Let $K(U)$ be a real smooth scalar gauge-invariant function, $W_\lambda=\exp(i\lambda K)$, and let
$$
\Gamma(K)=\kappa\sup_U\sum_e|\nabla_e K|^2.
$$
For every normalized form-domain vector $\psi$, exact expansion of the electric quadratic form and commutation of $K$ with $V(U)$ give
$$
E(\lambda)=\|A^{1/2}W_\lambda\psi\|^2=E(0)+b_\psi\lambda+c_\psi\lambda^2,\qquad
c_\psi=\kappa\int\|\psi(U)\|^2\sum_e|\nabla_eK|^2\,dU.
$$
Since $E(\lambda)\ge0$ for every real $\lambda$, $b_\psi^2\le4E(0)c_\psi$, including the case $c_\psi=0$. Thus
$$
\boxed{|\sqrt{E(\lambda)}-\sqrt{E(0)}|\le|\lambda|\sqrt{\Gamma(K)}.}
$$
The reverse inequality follows by applying the first inequality to $W_\lambda\psi$ with $-\lambda$. This avoids bounding the large bare ground electric energy. The same result for mixed states follows by applying the quadratic expansion to the trace form (or by purification). For a ground vector the linear coefficient vanishes, and the excitation is exactly $c_\Omega\lambda^2$.

## A cutoff-uniform gauge-invariant heat filter

Use the covariant spatial site Laplacian on fundamental color fields
$$
D_U=a^{-2}\sum_e T_e^*T_e,\quad T_e f=f_x-U_e f_y,\qquad
F_r(U)=\operatorname{Tr}\exp(-r^2D_U)
$$
on the physical torus of side $L$, with $a\le r\le L$. This is not the electric Casimir on configuration space. The trace is an actual scalar smooth gauge-invariant observable. The following estimates hold on **every** gauge configuration.

Write $t=r^2$. The path expansion of $e^{-sD_U}$ bounds the operator norm of each block of its kernel by the corresponding scalar continuous-time walk kernel $k_s(x,y)$: each product of link matrices is unitary. By Fourier expansion of the scalar torus heat kernel,
$$
k_t(x,x)\le C(a/r)^3,\qquad
\operatorname{Tr}e^{-(t/2)D_U}\le C L^3/r^3.
$$
Indeed $4a^{-2}\sum_i\sin^2(\pi j_i/n)\ge c|j|^2/L^2$ for the centered aliases, and the Gaussian lattice sum is at most $C(L/r)^3$ for $r\le L$. The normalization is $1/n^3$ on the diagonal. The spectral inequality $x e^{-tx}\le (C/t)e^{-tx/2}$ gives $\operatorname{Tr}D_Ue^{-tD_U}\le C L^3/r^5$.

Differentiation of the trace in an invariant unit Lie direction at link $e$ gives
$$
\partial_e F_r=-2t a^{-2}\operatorname{Re}\operatorname{Tr}
[(T_e e^{-tD_U/2})^*(\partial_e T_e)e^{-tD_U/2}].
$$
The Hilbert–Schmidt norm squared of $(\partial_eT_e)e^{-tD_U/2}$ is bounded by $Ck_t(y,y)$, since this operator reads one endpoint and applies a bounded Lie generator. Summing Cauchy–Schwarz over all links and a fixed orthonormal Lie basis, and using
$$
\sum_e\|T_e e^{-tD_U/2}\|_{\mathrm{HS}}^2
=a^2\operatorname{Tr}D_Ue^{-tD_U},
$$
we obtain
$$
\sum_e|\nabla_e F_r|^2
\le C t^2 a^{-4}(a/r)^3 a^2 L^3/r^5
=C a L^3/r^4 .
$$
This is a deterministic non-Abelian bound; neither a regular field chart nor an assumed ultraviolet probability estimate is used.

For the actual QCD electric coefficient $\kappa=c_e g^2/a$, take $K_r=F_r/g$. Then
$$
\Gamma(K_r)\le C L^3/r^4,\qquad
|\sqrt{E_{\rm after}}-\sqrt{E_{\rm before}}|
\le C|\lambda|\sqrt{L^3/r^4}.
$$
It holds with arbitrary dynamical quark masses and hopping (as long as the finite-cutoff Hamiltonian has the stated form and bottom), because the scalar intervention commutes with the matter term. For fixed physical $L,r$ it is uniform in $a$ and $g>0$. The same proof on a Dirichlet spatial cube of physical side comparable to $r$, with the killed scalar heat kernel, gives a cost $C/r$ in place of $C L^3/r^4$. Disjoint supports give additive $\Gamma$ for simultaneous scalar sources.

## Word energy and limitations

During true autonomous evolution the mean excitation is conserved. Between finitely many such pulses of strengths $\lambda_j$ and radii $r_j$, the maximum mean excitation is at most
$$
\left(\sqrt{E_{\rm init}}+C\sum_j|\lambda_j|\sqrt{L^3/r_j^4}\right)^2.
$$
This is a physical energy budget for a sequence without knowledge of the vacuum and without any assumption of a mass gap. Combined with [coherent capacity](coherent_capacity.md), a physical state-count upper bound would turn it into a register bound.

An additional, genuine requirement is a nonvanishing signal at fixed physical scales. The covariant Laplacian may acquire an ultraviolet scalar shift on rough gauge backgrounds; an unrenormalized heat trace could tend to zero. A uniform cost alone does not ensure the state or its local observations have changed appreciably. No nontrivial continuum response, efficient vacuum preparation, or continuum QCD capacity theorem is claimed.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
