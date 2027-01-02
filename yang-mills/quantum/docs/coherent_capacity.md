# Coherent energy-constrained capacity

**The [finite-dimensional fixed-error bounds](spectral_transfer.md#lean-verification) are formalized in Lean.** This note identifies the operational cost of an energy-limited quantum register in terms of actual spectral counting, including a reference system. It applies to the coupled QCD Hamiltonian as well as pure gauge Hamiltonians. It is not a proof of their continuum state count.

## Definition

Let $A\ge0$ be a self-adjoint Hamiltonian shifted by its ground energy, with a normalized zero-energy vector $\Omega$, and set
$$
N(\Lambda)=\operatorname{rank}{\bf1}_{[0,\Lambda]}(A).
$$
Assume the spectral projectors appearing below have finite rank. Write $d_*(E,\epsilon)$ for the least quantum register dimension of an encode–decode channel which preserves every system–reference state $\rho$ with $\operatorname{Tr}A\rho_S\le E$ to trace distance at most $\epsilon$. There is no preshared entanglement or alternative quantum channel; classical branch labels may be allowed in the lower bound. Trace distance means $\frac12\|\rho-\sigma\|_1$.

The [finite register model](../lean/Digitization/Capacity/RegisterProtocol.lean) lets the decoder use a classical branch label. The [trace criterion](../lean/Digitization/Capacity/TraceTests.lean) handles every finite ensemble with a finite reference and a bound on its total mean energy. [`coherent_tail`](../lean/Digitization/Capacity/SpectralRegister.lean) gives the boxed lower bound below in this finite model. [`small_error_growth`](../lean/Digitization/Capacity/RegisterGrowth.lean) gives the small-error limit for sequences of finite systems under the counting hypotheses stated [here](spectral_transfer.md#lean-verification). The infinite-dimensional formulation and the extension to arbitrary Schmidt weights remain analytical.

## Lower bound: coherent high-energy tails

For $0<p<1$, put $m=N(E/p)-1>0$ and choose an orthonormal family $v_1,\ldots,v_m$ orthogonal to $\Omega$ in the spectral window $[0,E/p]$. In a reference of dimension $m+1$ set
$$
\Phi_m=m^{-1/2}\sum_{j=1}^m v_j\otimes |j\rangle,\qquad
\Psi=\sqrt{1-p}\,\Omega\otimes |0\rangle+\sqrt p\,\Phi_m.
$$
Its system energy is at most $E$. Any output $\omega$ of an encoder with quantum dimension $d$ and a decoder has Schmidt number at most $d$ across the system and reference, even if the encoder sends a classical label: condition on each classical branch and use the Schmidt-rank constraint on every Kraus vector. Crucially, a channel on the system preserves the **reference marginal**. If $Q_R$ projects onto reference labels $1,\ldots,m$, the state $Q_R\omega Q_R/p$ has trace one and Schmidt number at most $d$. Cauchy–Schwarz on the at most $d$ Schmidt coefficients of a pure state, followed by convexity, gives
$$
\langle\Phi_m,\omega\Phi_m\rangle\le p\min(1,d/m),
\qquad \langle\Omega,0|\omega|\Omega,0\rangle\le1-p.
$$
This reference normalization is essential; using only the Schmidt-number bound on the unconditioned state loses a factor $p$.

Test $\omega-|\Psi\rangle\langle\Psi|$ against the norm-one Hermitian operator
$$
|\Omega,0\rangle\langle\Phi_m|+|\Phi_m\rangle\langle\Omega,0|.
$$
Error at most $\epsilon$ implies that the real part of the corresponding off-diagonal entry of $\omega$ is at least $\sqrt{p(1-p)}-\epsilon$. Positivity bounds its magnitude by $\sqrt{p(1-p)\min(1,d/m)}$. Consequently
$$
\boxed{d_*(E,\epsilon)\ \ge\
\bigl(N(E/p)-1\bigr)
\left(1-\frac{\epsilon}{\sqrt{p(1-p)}}\right)_+^2.}
$$
For $0<\epsilon<1/4$ and $p=4\epsilon^2$, the factor is bounded below by the positive constant $(1-1/\sqrt3)^2$; the memory in qubits is at least $\log_2(N(E/(4\epsilon^2))-1)-O(1)$. There is no logarithmic accuracy penalty outside the counting function.

One can strengthen the input by replacing the maximal window energy by the mean energy of the chosen eigenvectors, or the uniform Schmidt weights by any probabilities $\mu_j$ with $p\sum_j\mu_j E_j\le E$. The conditional Schmidt overlap is then bounded by the sum of the $d$ largest $\mu_j$, rather than $d/m$. This gives an explicit variational family of lower bounds without assuming a thermodynamic asymptotic.

## Upper bound and leading constant

For $P={\bf1}_{[0,\Lambda]}(A)$, compress a state to $P$ and redirect the discarded probability to the ground vector. This is a CPTP channel through dimension $N(\Lambda)$. For a purified input, write its vector as orthogonal components in $P$ and $1-P$, with discarded weight $u\le E/\Lambda$. The trace norm of their off-diagonal sum is $2\sqrt{u(1-u)}$, while replacing the tail density by the ground-state output costs trace norm at most $2u$. Purification and contractivity give error at most $\sqrt{u(1-u)}+u$ for every reference. In particular
$$
d_*(E,\epsilon)\le N(\Lambda)
\quad\text{if}\quad \sqrt{E/\Lambda}+E/\Lambda\le\epsilon .
$$
Thus the necessary and sufficient spectral threshold has the same leading coefficient $E/\epsilon^2$ in the small-error limit. More precisely, for any fixed $\eta>0$, take $p=(1+\eta)^2\epsilon^2$ in the lower bound and $\Lambda=(1+\eta)^2 E/\epsilon^2$ in the upper bound. For sufficiently small $\epsilon$ these sandwich $\log_2 d_*$ between $\log_2(N(E/((1+\eta)^2\epsilon^2))-1)-O_\eta(1)$ and $\log_2 N((1+\eta)^2E/\epsilon^2)$.

If a separate spectral theorem establishes $\log N(x)\sim C x^\alpha$ for $\alpha>0$, or more generally a divergent regularly varying $\log N(x)$, letting $\eta\downarrow0$ gives the leading constant
$$
\log_2 d_*(E,\epsilon)\sim\log_2 N(E/\epsilon^2).
$$
For a family of regulators the same squeeze holds only with the corresponding uniform spectral estimates. These spectral hypotheses concern the deduction of the asymptotic, not the finite-cutoff compression bounds themselves.

## Dynamics

For autonomous true evolution $e^{-itA}$, the upper construction can use the restriction $PAP$. Because $P$ commutes with $A$ and the redirection vector is a ground eigenvector, encoding, restricted evolution, and decoding have the same error as the static compression, uniformly for all times. Conversely a faithful simulation at any fixed time can be followed by the inverse unitary on the output in the dimension argument, so the lower bound applies to each such transition; it does not depend on which basis is used for the register.

For one prescribed energy-limited transition $W$ with output mean excitation at most $E'$ on the input class, compress to a common spectral threshold. The finite register operation is obtained by composing the isometric decoding, $W$, and the compression (a finite-dimensional CPTP map on the register). The trace error after decoding is bounded by the sum of the input and output compression errors, by contractivity. This is a dimension bound, not an efficient construction of the finite matrix or a bound on gates. A long sequence of such transitions requires control of accumulated errors. The independent [QCD energy transfer](qcd_energy_transfer.md) theorem supplies a mean-energy budget for one class of physical-scale unitary pulses.

In particular, this operational theorem transfers any fixed-physical-scale state-count bound for the actual coupled QCD Hamiltonian to a necessary and sufficient encoding dimension. It does not derive that missing state-count bound, mass gap, continuum limit, or efficient input-independent circuit.

## Related work

Energy-constrained finite-dimensional approximations are treated by [Shirokov](https://arxiv.org/abs/1707.05641); [van Luijk, Energy-Limited Quantum Dynamics](https://link.springer.com/article/10.1007/s00220-025-05282-w) studies energy-constrained channels and dynamics. The rank constraint here is obtained by a conditional reference-block coherence test, not a population test. The scope is a single coherent fixed-fidelity bottleneck rather than an asymptotic communication capacity. No publication priority or Lean verification is asserted.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
