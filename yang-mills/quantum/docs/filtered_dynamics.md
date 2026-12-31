# Filtered real-time dynamics

**Analytical result; independently reviewed on paper, not Lean-verified.** The following finite Hamiltonian construction has the matching quantum-register order of [Accuracy capacity](accuracy_capacity.md) for all finite autonomous time horizons at fixed lattice. It uses no supplied eigenvectors and gives a polynomial condition bound on the retained Gram matrix. Work to obtain its data is treated separately in [Euclidean data](euclidean_data.md).

## Filtered subspace and finite Hamiltonian

Let $A\ge0$ be self-adjoint with compact resolvent and $P_B={\bf1}_{[0,B]}(A)$. Take a finite bounded synthesis operator $L$ with $P_{2\Lambda}L$ having a uniformly bounded right inverse on the physical band. The [geometric frame](geometric_encoding.md) has this property at fixed constant resolution, with rank of the correct capacity order. Equivalently, if starting with an orthogonal geometric projector $P_0$ satisfying $\|(I-P_0)P_{2\Lambda}\|\le\eta<1$, invert $P_{2\Lambda}P_0P_{2\Lambda}\ge(1-\eta^2)I$ on the band to obtain the right inverse.

Choose $0<\delta<1/4$, $\tau=\Lambda^{-1}\log(C/\delta)$, and let $J=e^{-\tau A}L$ (apply the exact physical projection to the raw frame if needed, commuting with $A$). Form the finite Gram $G=J^*J$; retain its eigenvectors with eigenvalues at least $\gamma=c\delta^4e^{-4\tau\Lambda}\asymp\delta^8$. Let $S=J\,\operatorname{ran}{\bf1}_{[\gamma,\infty)}(G)$, and $P$ its orthogonal projection. It lies in $\operatorname{Dom}A$, has rank at most the initial frame size, and satisfies
$$
\inf_{u\in S}\|(A+\Lambda)^{1/2}(\psi-u)\|
\le C\delta\sqrt\Lambda\,\|\psi\|,\qquad \psi\in\operatorname{ran}P_\Lambda .
$$
Indeed, the bounded right inverse of $P_{2\Lambda}L$ gives coefficients $v$ with $P_{2\Lambda}Lv=e^{\tau A}\psi$ and $\|v\|\le Ce^{\tau\Lambda}\|\psi\|$. The filtered high-band error has form norm at most
$$
\sup_{x\ge2\Lambda}\sqrt{x+\Lambda}\,e^{-\tau x}\|Lv\|
\le C\sqrt\Lambda e^{-\tau\Lambda}\|\psi\|.
$$
For $v_{\rm bad}$ in the discarded Gram subspace, $\|Jv_{\rm bad}\|\le\sqrt\gamma\|v_{\rm bad}\|$ and $\|AJv_{\rm bad}\|\le C\tau^{-1}\|v_{\rm bad}\|$. Cauchy–Schwarz bounds the form norm by $C\sqrt\Lambda\gamma^{1/4}\|v_{\rm bad}\|$. The chosen threshold pays the factor $e^{\tau\Lambda}$. This buffered argument requires no gap at either energy threshold.

Let $R$ denote the Ritz projection on $S$ for the form of $A+\Lambda$, and $A_S=PA|_S$. Form best approximation and orthogonal projection imply $\|(I-R)P_\Lambda\|,\|(I-P)P_\Lambda\|\le C\delta$ in Hilbert norm. For $\psi\in\operatorname{Dom}A$,
$$
(A_S+\Lambda)R\psi=P(A+\Lambda)\psi,\qquad
A_S R\psi-R A\psi=(P-R)(A+\Lambda)\psi .
$$
On $P_\Lambda$ the last norm is at most $C\delta\Lambda\|\psi\|$. Comparing $R e^{-itA}\psi$ with $e^{-itA_S}R\psi$ by Duhamel and adding the projection errors yields
$$
\|e^{-itA}\psi-e^{-itA_S}P\psi\|\le C\delta(1+\Lambda |t|)\|\psi\|.
$$
The estimate is operator-norm on the band and so includes arbitrary references. For mean-energy inputs, select $\Lambda$ proportional to $(1+E_{\rm in})/\epsilon^2$, compare to the normalized band truncation by the energy tail, and take $\delta=c\epsilon/(1+\Lambda T)$. Projection and redirection followed by the finite unitary has trace error at most $\epsilon$ for all $|t|\le T$. Rank does not grow with $T$; only the filter precision changes. This achieves the matching quantum-register order in the fixed-lattice weak-coupling/accuracy regime, including for coupled matter. It does not assert constant total classical and quantum memory under refinement.

The finite matrix can be specified by $G_{ab}=\langle b_a,e^{-2\tau A}b_b\rangle$ and $K_{ab}=\langle b_a,Ae^{-2\tau A}b_b\rangle$, with physical projection inserted for a raw frame. In retained Gram coordinates it is $G_{\rm keep}^{-1/2}K_{\rm keep}G_{\rm keep}^{-1/2}$. The norm of $G$ is bounded and its retained inverse norm is $O(\delta^{-8})$. For finite-precision pruning choose a threshold within $[\gamma,2\gamma]$ at distance at least $c\gamma/d_0$ from Gram eigenvalues, where $d_0$ is initial frame dimension; such a threshold exists by interval counting. Standard spectral-projection and positive-inverse-square-root perturbation estimates give polynomial precision requirements in $d_0,\gamma^{-1},\Lambda,T,\epsilon^{-1}$. Concretely, align the exact and approximate retained coefficient subspaces by a unitary within $O(\|\Delta G\|/\text{buffer})$ of identity, then use the inverse-square-root bound $C\gamma^{-3/2}\|\Delta G_{\rm keep}\|$. The resulting finite Hermitian approximation can be exponentiated with unitary error controlled by its operator-norm error times $T$. The accuracy argument does not assume exact numerical Gram data.

## Scalar driven protocols

For the actual gauge Hamiltonian let $V_j=e^{i\lambda_j K_j(U)}$, where $K_j$ is a real smooth gauge-invariant scalar multiplier, and $L_j^2$ bounds $\sum_e|\nabla_eK_j|^2$ pointwise. It commutes with the magnetic and matter terms. With $\kappa$ the electric coefficient, the exact kinetic form expansion after a phase kick is $E+b\lambda+c\lambda^2$, $c\le\kappa L_j^2$; nonnegativity for every real $\lambda$ proves
$$
|\sqrt{E'}-\sqrt E|\le|\lambda_j|\sqrt\kappa L_j,\qquad
E_{\max}=\left(\sqrt{E_{\rm in}}+\sum_j|\lambda_j|\sqrt\kappa L_j\right)^2.
$$
Purification proves this for mixed states with references too. The autonomous intervals preserve the energy. For a finite protocol of $M$ kicks use the same subspace at $\Lambda=C(M+1)^2(1+E_{\max})/\epsilon^2$, and filter tolerance $\delta=c\epsilon/[(M+1)(1+\Lambda T)]$. The encoded kick is the contraction $C_j=P V_j|_S$ as a success operation, with complementary probability redirected to a fixed code state: this is exactly physical application followed by compression, a CPTP channel. The decoded error against the true path telescopes by contractivity; each true intermediate state obeys the mean-energy bound, and no energy bound is imposed on the approximate intermediate state. The total error is at most $\epsilon$. The finite kick matrix uses Euclidean data with a midpoint insertion $L^*e^{-\tau A}V_j e^{-\tau A}L$, including physical projections where needed. Approximate contraction matrices can be clipped at singular value one, with operator error at most twice the original approximation error; the induced channel error is bounded by a constant times that error.

For fixed $M$ and fixed relative work budget this is matching register size by the coherent-capacity lower bound. It is not a tight asymptotic in growing $M$ or arbitrary work, nor a theorem for every driven Hamiltonian or optimal total ancillary memory.

## Scope

Classical filtered subspace methods and Rayleigh–Ritz reduction are established; see [FEAST](https://arxiv.org/abs/1302.0432) and [quantum subspace diagonalization](https://arxiv.org/abs/2110.07492). The argument here combines a constant-resolution physical geometric frame with a buffered form-norm filter and a real-time error bound at the matching counting order. It does not claim novelty for spectral filtering or Gram pruning themselves. Efficient data generation, encoding, decoding and state preparation at fixed physical scales remain separate obligations.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
