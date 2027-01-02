# Euclidean data and vacuum preparation

**Analytical construction; not Lean-verified.** For the fixed finite $SU(N)$ lattice and bounded Wilson matter of [Lattice capacity](lattice_capacity.md), the Euclidean data of [Filtered dynamics](filtered_dynamics.md) admit a polynomial-work randomized approximation in inverse coupling, inverse accuracy and the other finite-lattice algorithm parameters. The polynomial and constants depend on the fixed lattice and Fock dimension. This is not a bound in $\log(1/g)$, not constant total classical memory, and not a uniform physical-refinement algorithm.

## Matrix path estimator

Use the known additive shift $A=H+C\ge0$, $C\ge\sup_U\|F(U)\|$. Relative-energy budgets can be translated with the fixed-lattice bounded ground energy. In original Haar coordinates the kinetic operator generates independent compact-group Brownian motions with variance proportional to $g^2$. The matrix potential
$$
V(U)=c_mg^{-2}W(U)I+F(U)+CI\ge0
$$
is pointwise positive Hermitian. Bounded-potential Feynman–Kac yields the Gram entry
$$
\langle b_i,e^{-tA}Q b_j\rangle
=\mathbb E\langle b_i(U_0),{\cal M}_t(U_\cdot)(U_\gamma b_j)(U_t)\rangle,
$$
where $U_0$ is Haar, $\gamma$ is Haar gauge transformation, $Q$ is the exact physical projection, and ${\cal M}_t$ is the ordered exponential of $-V$ along the path. The orientation of the matrix product is fixed by the semigroup composition. Every positive Hermitian increment is contractive, so $\|{\cal M}_t\|\le1$ including nondegenerate Wilson matter. The integrand has bound $\|b_i\|_\infty\|b_j\|_\infty$, polynomial in the inverse geometric mesh. No determinant positivity or vacuum sampling assumption enters.

With time step $\Delta=t/n$, sample the compact heat transitions and replace the ordered exponential by the product of exponentials at left endpoints. For two positive Hermitian generator paths, Duhamel and contractivity bound the product discrepancy by the integral of the generator differences. The fixed-lattice potential has Lipschitz bound $C/g^2$ and Brownian increments have expected distance at most $Cg\sqrt\Delta$; the expected matrix discrepancy is at most $Ct\sqrt\Delta/g$. Multiply by the endpoint bounds for the entry bias. Hence polynomially small $\Delta$ suffices for any specified absolute accuracy. The sampled Brownian endpoints have the correct law; the time step concerns the potential product, not endpoint approximation. A single path can be streamed with only its current configuration and matrix product. Independent bounded estimates give polynomial sample complexity by Hoeffding, for complex entries applied to both real components.

A compact heat transition of duration $s$ on fixed $SU(N)$ is sampled from its normalized character expansion $\sum_\lambda d_\lambda\chi_\lambda(U)e^{-s C_2(\lambda)}$. The Casimirs have quadratic growth and dimensions polynomial growth in highest-weight norm; truncation at a polynomial cutoff in $1/s$ and inverse tolerance bounds the uniform tail, and also gives a polynomial density envelope. Characters in this fixed rank are Schur polynomials, evaluable to the required precision using their polynomial recurrences, including at repeated eigenvalues. Clamping a uniformly approximated density to nonnegative values and normalizing changes the continuous target by a controlled integral error. Rejection against Haar has expected work polynomial in $1/s$; cap the retries to budget failure. For finitely many time steps, sum the per-transition approximation errors.

For finite-bit approximations, couple rather than compare a discrete Haar draw in total variation to a continuous one. Haar $SU(N)$ can be produced by Gaussian QR with adjustment of the last column's determinant. The Gaussian tails and the smallest-singular-value tail in fixed dimension permit polynomial precision and a polynomial exceptional-event budget. On the good condition event the QR map is Lipschitz with polynomial constant. Couple the acceptance uniforms in rejection sampling; the truncated heat kernel has polynomial sup and derivative bounds in the truncation parameters, so quantized proposals and density evaluations give polynomially controlled acceptance mismatches. Accumulate position errors in invariant metrics under the finite group products. The explicit frame columns are Lipschitz with polynomial constants, and approximating $V$ by symmetrized positive-semidefinite matrices preserves contractivity, so the matrix-exponential precision errors sum rather than amplify exponentially. These bounds permit polynomial precision and work at fixed dimension for a requested entry accuracy and failure probability. They do not constitute a practical low-workspace simulator at growing volume.

The stiffness entry $\langle b_i,Ae^{-2\tau A}Qb_j\rangle$ is minus the derivative in $t=2\tau$ of the Gram entry. Approximate it by a finite difference; the operator derivative bound $\|A^2e^{-tA}\|\le C/t^2$ controls its bias. A midpoint insertion of a bounded scalar phase in the driven protocol has modulus one, and has the same contraction and precision bounds when its prescribed evaluation and Lipschitz bounds are polynomial. Taking a union bound over the finite matrix and using the buffered Gram threshold gives polynomial work in inverse precision, $g^{-1}$, $\tau+\tau^{-1}$, and frame size. Storing and processing the full finite matrices can cost polynomial classical memory. No logarithmic-register advantage for that classical computation is asserted.

## Adaptive encoded pure-gauge vacuum

For the actual finite pure-gauge Hamiltonian the compact strictly positive heat kernel and bounded real potential yield a positivity-improving semigroup, compact resolvent and a unique physical ground state (gauge invariance follows from uniqueness). Its first finite-volume spectral gap is positive, but no uniform lower bound is assumed. The finite code permits preparation of this ground state **in encoded form**, with a fidelity certificate and without a supplied gap or vacuum.

Let $A$ denote the known nonnegative shifted Hamiltonian, with ordered eigenvalues $\lambda_j$. As in [Filtered dynamics](filtered_dynamics.md), $R$ is the Ritz projection for $a_\Lambda=\langle (A+\Lambda)^{1/2}\cdot,(A+\Lambda)^{1/2}\cdot\rangle$. If $\psi$ is normalized in the low band, the form-norm approximation and Ritz orthogonality give
$$
\langle\psi,(I-R)\psi\rangle
=a_\Lambda((I-R)(A+\Lambda)^{-1}\psi,(I-R)\psi),\qquad
|\langle\psi,(I-R)\psi\rangle|\le C\delta^2.
$$
Thus $\|R\psi\|^2\ge1-C\delta^2$, and $a_\Lambda(R\psi,R\psi)\le a_\Lambda(\psi,\psi)$. On the span of the first $j$ eigenvectors with $\lambda_j\le\Lambda$, min-max for the finite Hamiltonian yields
$$
\lambda_j\le\mu_j\le\lambda_j+C\delta^2\Lambda=: \lambda_j+\beta .
$$
This quadratic error is important for certification.

Compute finite matrix data to accuracy giving operator error $\beta_{\rm num}\ll\beta$ after buffered Gram pruning and normalization, and approximate its first two eigenvalues $\widetilde\mu_1,\widetilde\mu_2$. If $\widetilde\mu_2+\beta_{\rm num}\le\Lambda$, both exact eigenvalues lie in the range of the bound. A certified lower gap and upper ground excitation of the computed normalized Ritz vector are
$$
\Delta_{\rm cert}=\widetilde\mu_2-\widetilde\mu_1-\beta-2\beta_{\rm num},
\qquad
E_{\rm exc}\le\beta+2\beta_{\rm num}.
$$
When $\Delta_{\rm cert}>0$, the squared fidelity defect relative to the unique true vacuum is at most $E_{\rm exc}/\Delta_{\rm cert}$ by spectral decomposition. Increase the cutoff if required, then decrease $\delta$ until the desired fidelity tolerance is certified. Compact resolvent and uniqueness guarantee termination on the finite pure-gauge lattice; the work is polynomial in the inverse actual finite-volume gap and inverse precision in the fixed-lattice parameter model above. The gap need not be known before starting; no bound uniform in $g$ or lattice refinement is proved. A finite encoded vector can be synthesized from its coefficients; efficient physical decoding remains separate. For general coupled Wilson matter, uniqueness of the specified physical ground state is not established by this argument, so the adaptive certificate need not terminate in a degenerate sector.

The construction therefore differs from an energy-only variational estimate, which cannot certify ground fidelity in the absence of a separated ground eigenvalue. It does not claim uniform continuum vacuum preparation or a mass-gap result.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
