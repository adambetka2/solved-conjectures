# Weak-coupling digitization of compact gauge fields

**Status.** Partial Lean formalization verified under [`Digitization`](../lean/Digitization.lean) and type-locked in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean) (target `weak-coupling-digitization`, 71 theorem roots across all three notes; 31 theorem roots for this note). See [Lean formalization and scope](#lean-formalization-and-scope) below for the exact theorem list, separation between concrete $SU(N)^M$ results and abstract finite-shell / bounded-operator / scaling results, and unformalized bridges and external circuit primitives. The starting point is the verified [single-link energy inequality](../../proofs/link-energy/PROOF.md). The continuum limit, state preparation and circuit implementation are separate problems.

## Hamiltonian and error criteria

Let $G=SU(N)$, $N\geq2$. Use a finite cubic spatial lattice with bounded plaquette incidence and four distinct links in each plaquette. On the product of normalized Haar spaces put
$
 K_e=-\Delta_e,\qquad V_p=1-\frac1N\operatorname{Re}\operatorname{tr}U_p,\qquad
 H_g=g^2\sum_e K_e+g^{-2}\sum_p V_p.
$
The metric for $K_e$ is fixed and bi-invariant. Fixed changes of normalization are absorbed into constants. Time is lattice time, $0<g\leq1$, and $N$ and spatial dimension $D$ are fixed. Write $T_e=g^2K_e$, $B_p=g^{-2}V_p$, $B=\sum_p B_p$, $A_g=H_g-E_0$, and $\Pi_E=\mathbf 1_{[0,E]}(A_g)$.

The physical space is the common fixed space under vertex gauge transformations. The unrestricted ground energy equals the physical ground energy: the heat kernel of the product Laplacian is strictly positive on the compact connected configuration manifold, and bounded real multiplication potentials preserve positivity improvement by the Feynman–Kac formula. The lowest eigenvector is therefore unique up to scalar, strictly positive, and invariant under the gauge group. Compact resolvent follows from ellipticity and compactness. This argument requires neither a uniform spectral gap nor a continuum construction.

We distinguish three tasks:

1. Global norm approximation of every unit vector in the genuine physical window $\operatorname{ran}\Pi_E$ and its evolution for $|t|\leq T$, by a finite-dimensional simulator.
2. Uniform approximation of bounded local observables on that same class, with a supplied initial reduced state on a finite causal region. This is not global wavefunction recovery.
3. Gate complexity of evolution once the encoded input is supplied. Preparing the physical vacuum or its reduced state is not included.

## 1. Joint electric concentration

The repository's theorem [$\texttt{complex\_weak\_form\_relative\_uniform}$](../../lean/MassGap/QuantumRigidity/SUNWeakForm.lean) gives, in its normalization, a local form estimate with remainder $C_N\sqrt{\kappa(\kappa+J k)}$ for $k$ incident plaquettes. Substituting $\kappa=g^2$, $J=g^{-2}$, gives
$
 T_e\leq A_g+C_N
 \tag{1}
$
as closed quadratic forms. To identify the witnessed differential form of the repository with this standard compact-group form, the continuous directional derivatives are weak derivatives by Haar translation and integration against smooth tests. Smooth functions belong to the witnessed core and are dense in $H^1$; the potentials are bounded. Hence the Rayleigh infimum agrees with that of the closed form, and the inequality extends by approximation.

### 1.1 Simultaneous freezing

For an arbitrary set $S$ of links, the argument strengthens to
$
 \sum_{e\in S}T_e\leq A_g+C_N|S|.
 \tag{2}
$
In particular, the coefficient of $A_g$ does not grow with $S$.

Indeed, freeze the selected link arguments to a tuple $u$ and remove only their derivatives. Denote the infimum of the complementary Rayleigh quotients over frozen tuples and complementary wavefunctions by $F_S$. Slicing a smooth vector at $u$ gives $H_g\geq \sum_{S}T_e+F_S$.

For the reverse comparison of ground energies, choose any near-minimizing frozen tuple and complementary wavefunction and restore each frozen link with a normalized smooth packet supported within distance $Cg$ of its frozen value. Use a central, inversion-symmetric packet at the identity, translated to the frozen value. Its kinetic energy is bounded by $C_Ng^{-2}$. The expected matrix in the defining irreducible representation is $\lambda_g I$ at the identity, by conjugation symmetry; inversion symmetry makes $\lambda_g$ real, and the identity $1-\operatorname{Re}\operatorname{tr}U/N=\|U-I\|_F^2/(2N)$ gives $1-\lambda_g=O(g^2)$.

For a plaquette incident to $s$ frozen links, independent packet integration multiplies the frozen trace by $\lambda_g^s$, regardless of the orientations. The change in its normalized deficit is at most $C_N s g^2$. Bounded incidence and the kinetic packet estimates give $E_0\leq F_S+C_N|S|$. The trial need not be gauge invariant because the two ground energies agree. Combining the inequalities proves (2), initially on the core and then on the closed form.

### 1.2 A weighted window estimate

Let $Q_{e,j}$ denote the spectral shell $j=\lfloor\sqrt{K_e}\rfloor$. Multiplication by a defining or dual matrix coefficient changes $\sqrt{K_e}$ by at most a fixed constant: on the tensor product of an irrep with a defining or dual irrep, the norm of the tuple of Lie generators is at most the sum of the two Casimir radii. Tensor reciprocity gives the reverse inequality. Consequently a Wilson multiplier changes an affected shell index by at most $J_N$, and acts on no other shell index. For a bounded multiplier $V_p$, a fixed-offset block $\sum_j Q_{j+k}V_pQ_j$ has norm at most $\|V_p\|$, by orthogonality of input and output blocks; the same holds for joint shells.

Define
$
 F(q)=q\operatorname{arsinh}q-\sqrt{1+q^2}+1,\qquad
 \phi_g(j)=\alpha g^{-2}F(g^2j).
$
Here $\alpha>0$ is sufficiently small, depending only on the group and incidence. For a set $S$, let
$
 W_b=\exp\left(\min\left\{b,\sum_{e\in S}\phi_g(j_e)\right\}\right).
$
The weight is bounded, invertible and commutes with the kinetic form and gauge transformations. For two shells coupled by a plaquette, the relative squared difference of their weights is
$
 \frac{(w_i-w_j)^2}{w_iw_j}
 =4\sinh^2\left(\frac{\log(w_i/w_j)}2\right)
 \leq C_N\alpha^2g^4\sum_{e\in S\cap p}(j_e+J_N)^2.
$
For the last inequality, integrate $\phi_g'(q)=\alpha\operatorname{arsinh}(g^2q)$ over the shell displacement, bound the sum of at most four terms by four times their maximum, and use $\sinh(cx)\leq c\sinh x$ for $0\leq c\leq1$. Capping the weight can only decrease the logarithmic difference.

Put $u=W_b\psi$. The block estimate, $2ab\leq a^2+b^2$, and bounded incidence show that the weighted double commutator is bounded in quadratic form by
$
 \left|\langle\psi,[W_b,[A_g,W_b]]\psi\rangle\right|
 \leq C_N\alpha^2\left(\sum_{e\in S}\langle u,T_eu\rangle
                +g^2|S|\|u\|^2\right).
$
Only incident plaquettes occur: their $g^{-2}$ factors cancel two powers of $g$ in the relative squared difference. These identities can first be checked on finite shell sums and then passed to the closed form.

Choose a unit vector $\psi\in\operatorname{ran}\Pi_E$ maximizing $\|W_b\psi\|$, which exists by finite rank of the window. The weighted energy identity is
$
 \langle u,A_gu\rangle
 =\operatorname{Re}\langle W_b^2\psi,A_g\psi\rangle
  +\tfrac12\langle\psi,[W_b,[A_g,W_b]]\psi\rangle .
$
The first term is at most $E\|W_b\Pi_E\|^2=E\|u\|^2$. Applying (2) to $u$ and absorbing the double commutator yields
$
 \tfrac12\sum_{e\in S}\langle u,T_eu\rangle
 \leq (E+C_N|S|)\|u\|^2.
$
At least half the weighted mass is where $\sum_{e\in S}T_e\leq4(E+C_N|S|)$. On this event $\sum\phi_g(j_e)\leq(\alpha/2)\sum g^2j_e^2$, because $F(q)\leq q^2/2$. Hence $\|W_b\Pi_E\|\leq C_N\exp(C_N(E+|S|))$, uniformly in $b,g$, and the volume. Pass to the increasing limit in the weights.

In particular, with harmless shell-rounding corrections,
$
 \left\|\prod_{e\in S}\mathbf1_{\sqrt{T_e}>R_e}\Pi_E\right\|
 \leq C_N\exp\left(C_N(E+|S|)
      -c_N\sum_{e\in S}g^{-2}F(g(R_e-g)_+)\right).
 \tag{3}
$
The projectors in (3) commute, but no independence is used. Since $F(q)\asymp q^2$ for $q\leq1$ and $F(q)\asymp q\log(1+q)$ for $q\geq1$, the single-link tail is Gaussian in $g\sqrt{K_e}$ until the crossover, and faster than exponential in the Casimir radius far beyond it. In particular
$
 \|T_e\Pi_E\|\leq C_E,\qquad
 \|(T_e-R^2)_+\Pi_E\|
 \leq C_N\exp(C_NE-c_Ng^{-2}F(gR))
 \tag{4}
$
after changing constants and taking $R\geq1$; a polynomial energy factor is absorbed by reducing the exponent. The estimates hold along the exact evolution, which preserves the window.

For fixed threshold $R$ large enough, (3) also gives exponential suppression in the size of any connected set of high-electric links. A bounded-degree link graph has at most $C_D^k$ connected $k$-sets containing a specified link, by encoding a depth-first spanning-tree walk. A union bound then gives an exponentially small probability of a high-electric cluster of size $k$ at that link. This is an equal-time joint measurement statement, not an independence statement across time.

### 1.3 Hard-wall evolution without a bare magnetic prefactor

Let $P_L$ be the tensor product of link Casimir radius cutoffs at $L$, and $A_L$ the actual hard-wall form compression of $A_g$. For $L\geq C_N/g$, construct a scalar shell taper $f_L$ equal to one below $L/2$, zero outside $L$, and with slope $O(L^{-1})$. Let $F_L$ be its product over links and $G_L=1-F_L$. Thus $F_L\psi$ lies in the cutoff form space.

The form projection
$
 w(\psi)=(A_L+1)^{-1}P_L(A_g+1)\psi
$
minimizes the $(A_g+1)$-form error on that space. Set $e(\psi)=\psi-w(\psi)$. Testing with $F_L\psi$ and applying the weighted identity to $G_L$ gives
$
 \|e(\psi)\|^2\leq\|G_L\psi\|_{A_g+1}^2
 =\operatorname{Re}\langle G_L\psi,G_L(A_g+1)\psi\rangle
   +\tfrac12\langle\psi,[G_L,[A_g,G_L]]\psi\rangle .
$
For each plaquette the double commutator has norm $O((gL)^{-2})$, since a shell transition changes a product taper by $O(L^{-1})$. Moreover its input and output are both supported where some incident shell exceeds $L/2-J_N$: otherwise both taper values agree. The window estimate (3) bounds the vector on this event. A union bound for the first term and a sum over plaquettes for the second give
$
 \|e\Pi_E\|\leq C_N\sqrt{M(1+E)+P/(gL)^2}\,
  \exp(C_NE-c_Ng^{-2}F(g^2(L/2-J_N)))
$
where $M,P$ are the link and plaquette counts. No coefficient $g^{-2}$ without a compensating cutoff factor is introduced.

For the exact $\psi_t=e^{-itA_g}\psi$ one has
$
 (i\partial_t-A_L)w(\psi_t)=-P_Le((A_g+1)\psi_t).
$
Duhamel, normalization of $P_L\psi$, and the triangle inequality bound the full norm error by $[3+T(1+E)]\|e\Pi_E\|$. Both the true and compressed Hamiltonians may be evolved without knowing the vacuum shift, since the common scalar phase cancels. A sufficient radius is
$
 L=C_N(g^{-1}\sqrt{\mathcal A}+\mathcal A),\qquad
 \mathcal A=1+E+\log\frac{(2+M)(2+T)(2+E)}{\epsilon}.
 \tag{5}
$
For fixed volume, window, time and error, this is $O(g^{-1})$ without an extra logarithm of inverse coupling. The Peter–Weyl dimension estimate $\sum_{c(\lambda)\leq L^2}(\dim\lambda)^2=O_N((1+L)^{N^2-1})$ gives the original-link register upper bound.

For completeness, a matching original-link lower bound at fixed finite geometry is obtained from a physical vector in the same window and a genuine four-link square. A small-cap product trial gives $E_0\leq C M$; positivity of the local magnetic energy therefore implies the plaquette holonomy lies within radius $Ag$ of identity with probability at least $1-\delta$, for $A$ fixed. Write it as $UV(y)^{-1}$, with $U$ the selected link and $V(y)$ the complementary staple. Gauge invariance makes $V(y)$ Haar distributed under the restricted gauge-invariant squared wavefunction. For arbitrary rank-$d$ projector $P_e$ on this original link, sectionwise Cauchy–Schwarz on the cap and Haar averaging yield
$
 \|P_e\mathbf1_{\|U-V(y)\|\leq Ag}\psi\|^2
 \leq d\,\mu(B_{Ag})\|\mathbf1_{\|U-V(y)\|\leq Ag}\psi\|^2.
$
For example, write the trace of the cap multiplier restricted to $\operatorname{ran}P_e$ as a sum over an orthonormal basis; averaging the cap center over Haar gives $d\,\mu(B_{Ag})$. The Haar cap volume is $O_N(g^{N^2-1})$ by the local exponential chart. The omitted vector has norm at most $\sqrt{\delta}$. Any fixed positive required retention gives $d=\Omega(g^{-(N^2-1)})$. This lower bound concerns independently embedded original links, not arbitrary nonlocal encodings, and requires a link in a genuine plaquette.

## 2. Coupling-independent local prediction

Fix a bounded self-adjoint observable $O$ supported on a fixed set $X$ of links, $\|O\|\leq1$. Let $\Lambda_r$ be the $r$-neighborhood in the link graph where adjacency means sharing a plaquette. Define the comparison Hamiltonian
$
 H_r=B+\sum_{e\in\Lambda_r}\min(T_e,R^2).
 \tag{6}
$
Every original magnetic term remains present. Only exterior electric terms are deleted, and interior electric energies are capped. This is the point at which the full compact multiplication algebra is essential.

Write $C_e=\min(T_e,R^2)$. The interaction picture with respect to $B$ has terms $e^{isB}C_ee^{-isB}$. All $B_p$ commute. Thus each dressed term has norm at most $R^2$ and support only on the union of the plaquettes incident to its link. Likewise $e^{itB}Oe^{-itB}$ has at most one fixed support enlargement. Bounded finite-range time-dependent Lieb–Robinson estimates apply in this picture without a bare $g^{-2}$ in the velocity. In particular, comparing $H_r$ with $H_{\lfloor r/2\rfloor}$ in this same picture gives
$
 \|\tau_r^t(O)-\tau_{\lfloor r/2\rfloor}^t(O)\|
 \leq C_X(1+r)^D(1+R^2|t|)
       e^{C_NR^2|t|-c_Nr/2}.
 \tag{7}
$
Only omitted capped generators enter this comparison, and each has a fixed support diameter. This follows by restriction Duhamel and the usual bounded interaction commutator iteration. It is not a state-independent Lieb–Robinson estimate for the original unbounded Hamiltonian.

The exact support of $\tau_r^t(O)$ is contained in $S_r=\Lambda_r^{+1}$: any magnetic term not incident to $\Lambda_r$ commutes with the retained terms and $O$, and hence cancels from the Heisenberg evolution. Thus its expectation can be computed from the initial reduced state on $S_r$; that state need not be a singlet at the new boundary.

Let $\psi_s=e^{-isH_g}\psi$ with $\psi\in\operatorname{ran}\Pi_E$. Differentiate $\langle\psi_s,\tau_r^{t-s}(O)\psi_s\rangle$ for $0\leq s\leq t$, in the weak commutator sense. This is legitimate for bounded $O$ without requiring it to preserve the domain of $H_g$: $\psi_s\in D(H_g)$, and $H_r$ is bounded at each fixed $g$ on the finite lattice. Each interior error term costs at most $2\|(T_e-R^2)_+\psi_s\|$. Exterior $T_e$ with $e\notin S_r$ commutes strongly with the comparison readout, giving zero. For each of the remaining exterior links subtract the smaller supported observable $\tau_{\lfloor r/2\rfloor}^{t-s}(O)$ inside the weak commutator. It commutes strongly with $T_e$; hence the contribution is bounded by $2\|T_e\psi_s\|$ times (7). Importantly these moments are evaluated on the *true* evolving state, not on the capped dynamics. Summing and integrating gives, for $r$ large enough,
$
 |\langle\psi,\tau_H^t(O)\psi\rangle-
   \langle\psi,\tau_r^t(O)\psi\rangle|
 \leq C_{E,X}T(1+r)^{2D}
 \left[e^{-c_N R}+(1+R^2 T)e^{C_NR^2T-c_Nr/2}\right].
 \tag{8}
$
The constants are independent of $g$ and ambient volume. One can choose $R=O_{E,X}(1+\log((1+T)/\epsilon))$ and $r=O_{E,X}((1+T)[1+\log((1+T)/\epsilon)]^2)$ for error $\epsilon$. In the Gaussian weak-coupling regime $g^2(1+E+\log((1+T)/\epsilon))\leq1$, (4) instead gives $R=O(\sqrt{1+E+\log((1+T)/\epsilon)})$ and a radius $O((1+T)(1+E+\log((1+T)/\epsilon)))$, with fixed geometry constants. Smaller boxes can be taken whole.

To digitize the comparison region, first use (3) to project the supplied reduced state to a product electric band $L_0=O(g^{-1})$ at fixed patch, window and error. The projection of a purification of the actual initial state has small norm loss by a union bound. The capped kinetic is diagonal in the shells, and the magnetic terms shift each shell by a bounded amount. In the capped-kinetic interaction picture, for initial band $L_0$, all Dyson coefficients of order $k<m$ agree with hard-wall evolution at band $L_1=L_0+C_Nm$. The norm of the omitted series in either evolution is at most $\sum_{k\geq m}(C\,T|S_r|g^{-2})^k/k!$. Taking $m\geq 2e C\,T|S_r|g^{-2}+C\log(1/\epsilon)$ suffices. Readouts use their actual bounded compression. This comparison does not assume projected magnetic terms commute.

Consequently, at fixed $N,X,E,T,\epsilon$, the local prediction admits a product logical register of $O(\log(2+1/g))$ qubits **in total**, independent of ambient volume. Ordinary locality bounds based on the norm of magnetic interactions scale their radius with $g^{-2}$; (8) removes that coupling dependence in the low-energy expectation criterion, not in an unrestricted operator-norm light cone. Electric-energy expectation can be included by clipping the normalized readout first using (4). A generic unbounded magnetic readout needs additional control.

## 3. Gate complexity: magnetic fast-forwarding

The exact transform of Schmidhuber and Harrow [6], Proposition 4.7 and Theorem 4.8, gives a sampling isometry $J_b$ of the $SU(N)$ band $\lambda_1\leq b$ to a positive-weight quadrature grid with clean circuit error $\delta$, including arbitrary reference systems, in $\operatorname{poly}(N,\log b,\log(1/\delta))$ gates and qubits. Lemma 4.9 gives bandwidth increase at most one under a defining or dual matrix coefficient; the Casimir on labels has $c(\lambda)\geq c_N\lambda_1^2$ and is computed by arithmetic. The following construction uses this transform, not a new Fourier transform.

### 3.1 Cap before sampling

For the global physical window, let $\mathcal A$ be as in (5) and choose $R=C_N(\sqrt{\mathcal A}+g\mathcal A)$. The cap $H_c=B+\sum_e C_e$ with $C_e=\min(T_e,R^2)$ obeys
$
 \|(e^{-itH_g}-e^{-itH_c})\Pi_E\|
 \leq T\sum_e\|(T_e-R^2)_+\Pi_E\|\leq\epsilon/10
$
by (4). This Duhamel bound uses the true window throughout. The supplied normalized initial electric-label state is projected to a product highest-weight band $b_0\leq C_N(g^{-1}\sqrt{\mathcal A}+\mathcal A)$, with another small norm error. All projections and exact compact cap dynamics commute with the gauge action.

Take $b\geq b_0+m$, where $m\geq 2eT(2P/g^2+MR^2)+C\log(1/\epsilon)$. Work on the whole padded sampling register, not the projected magnetic matrix. For each link define $C_e^{\mathrm{grid}}=J_{b,e}C_eJ_{b,e}^*$ tensored with identity on all other link registers, zero off the local sampling code. Use $D_B$, the diagonal evaluation of the true sum of Wilson potentials at grid addresses (arbitrarily bounded local extension on invalid addresses). In particular all $D_{B_p}$ commute on the whole register. The grid Hamiltonian is $D_B+\sum C_e^{\mathrm{grid}}$.

If $f$ and $B_pf$ are both in the band, exact weighted point evaluation gives $D_{B_p}Jf=JB_pf$. The capped electric terms preserve the band. Thus all powers of degree less than $m$ acting on the initial band agree through $J$ for the full compact capped Hamiltonian, its actual hard-wall compression at $b$, and this full-grid matrix. Each exponential differs from the common Taylor polynomial by at most $\sum_{k\geq m}[T(2P/g^2+MR^2)]^k/k!$, which is at most $2^{1-m}$ with the stated buffer. The buffer may grow as $g^{-2}$, but only its logarithm enters grid address and label sizes. Intermediate grid vectors need not remain in the sampling code; final code leakage is bounded by this comparison.

### 3.2 Implemented finite operators

Let $U_e$ be the clean Fourier circuit at band $b$, with error $\delta$ on the valid input subspace. Extend the finite diagonal cap $L_e$, zero when input labels or scratch registers are invalid, to the full input register. Define $\widetilde C_e=U_e L_e U_e^*$. Since the diagonal cap is supported on valid clean labels,
$
 \|\widetilde C_e-C_e^{\mathrm{grid}}\|\leq2R^2\delta
$
on the *whole* padded register, not just its code. This uses the forward isometry error on its domain and does not assume an accurate inverse on arbitrary grid vectors. Choose $\delta\leq\epsilon/[C(1+T)M(1+R^2)]$; likewise approximate the diagonal Wilson values with $O(\log((1+T)M/(\epsilon g^2)))$ precision bits. The resulting $\widetilde D_B$ is exactly diagonal, still a sum of local plaquette phases. Total generator error times $T$, and the forward and final inverse transform errors, are within the allocated norm error. Arithmetic of the grid addresses uses the Givens coordinate formula and Wilson trace evaluation in [6, §4.3, Corollary 7.11].

The interaction-picture generator is now
$
 H_I(s)=e^{is\widetilde D_B}\left(\sum_e\widetilde C_e\right)
                   e^{-is\widetilde D_B}.
$
Each summand has norm at most $R^2+1$ and support on the star of its link, because the fast multipliers commute. The phase $e^{-is\widetilde D_B}$ can be computed directly by reversible Wilson trace arithmetic, including controlled time registers. Its magnitude increases numeric bit precision, not the number of phase calls.

For a block of $K$ terms, block encode their sum with normalization $K(R^2+1)$: compute the normalized diagonal cap on valid labels, perform a controlled rotation (zero block value on invalid labels), conjugate by $U_e$, and use uniform linear combination of unitaries over the $K$ terms. The cost is polynomial in $K,N,\log b,\log(1/\delta)$. Controlled conjugation by the fast diagonal phase provides the interaction-picture oracle of Low–Wiebe [7, Lemma 6]; its time discretization uses only logarithmically many additional bits in the fast norm. The residual, not the magnetic norm, supplies the leading query normalization.

### 3.3 Spatial decomposition

Apply the local overlap decomposition of Haah–Hastings–Kothari–Low [8, Lemma 6] to $H_I(s)/(R^2+1)$ over time intervals of normalized length $O(1)$. The decomposition proof uses bounded finite-range time-dependent Lieb–Robinson estimates; it does not require the separate slowly varying hypothesis used in [8] for generic block synthesis, since we supply the block synthesis explicitly. A logarithmic overlap in spacetime volume and inverse tolerance suffices. There are $O(M(1+T(R^2+1)))$ block evolutions, each on at most polylogarithmically many link registers.

For a block, retain precisely the dressed generators whose declared star is contained in it. Their restricted interaction-picture Hamiltonian is $e^{isB_I}C_Ie^{-isB_I}$, where $B_I$ sums the diagonal plaquettes touching retained centers and $C_I$ sums the corresponding caps. Omitted plaquettes commute with all retained caps. On interval $[s,s+\tau]$ its exact propagator is
$
 e^{i(s+\tau)B_I}e^{-i\tau(B_I+C_I)}e^{-isB_I}.
$
Low–Wiebe simulates the middle factor with residual normalization at most $K(R^2+1)$, and $|\tau|=O((R^2+1)^{-1})$, so its query count and arithmetic costs are polynomial in block size and the logarithmic accuracy parameters. The outer phases and final full magnetic phase use the same direct arithmetic. Inverse blocks use the inverse circuit. Sum all decomposition, simulation, cutoff and arithmetic errors and decode through the inverse transform; forward closeness on the code suffices for the inverse at the code-close output.

This gives a gate bound of the form
$
 G_{\rm evol}\leq C_N M(1+TR^2)\operatorname{poly}_N
  \left(\log\frac{(2+M)(2+T)(2+E)(2+g^{-1})}{\epsilon}\right).
 \tag{9}
$
For fixed $E$ this is near-linear in lattice spacetime volume up to polylogarithms, with polylogarithmic dependence on inverse coupling. The ideal finite hard-wall reference is exactly gauge equivariant; the constructed grid circuit approximates its action on the supplied input with controlled norm leakage. It does not impose exact gauge covariance at every intermediate grid operation. Logical input/grid registers use logarithmically many bits per link; circuit work registers add polynomial logarithmic overhead. For a local prediction apply the same construction to (6) on $S_r$. The size of that register is independent of $g$ and ambient volume at fixed local task parameters, and bounded observables must additionally be efficiently measurable. Wilson trace arithmetic and electric-label measurements are examples.

## Relation to existing results and limits

Fang and Tong [3] derive analogous Agmon action bounds for $U(1)$, with real-time global truncation error and fixed-region lattice counts. The non-Abelian extension of the weighted estimate requires the Casimir shell argument above. The soft form-test dynamics removes the bare prefactor in their first-commutator Duhamel comparison. Liang and Qian [4] develop sharp fixed-coupling compact $U(1)$ spectral-window tails. Tong et al. [2] address dynamical truncation starting from controlled local quantum numbers and nearly linear spacetime simulation; Rhodes et al. [5] develop advanced gauge simulation algorithms, including commutativity-aware locality. Neither the Agmon method nor interaction-picture algorithms are introduced here.

Schmidhuber and Harrow [6, Theorem 7.15 and Appendix E.2] already simulate arbitrary $SU(N)$ using their exact Fourier grid, with leading cost proportional to $M(1+T N/g^2)$ in lattice units for pure gauge. Their theorem applies to arbitrary inputs in a supplied electric band; the narrower physical spectral-window input allows (9) through the cap error and magnetic fast-forwarding. They fast-forward the electric diagonal term and block encode the magnetic interaction. The buffered full-grid method above reverses those roles without claiming that the projected magnetic matrices commute.

The cited comparisons were checked against the statements and proof sections, not merely titles. No assertion of exhaustive literature coverage or publication priority is made. Neither (8) nor (9) proves a coupling-independent physical-time causal radius after $a\to0$: if $t_{\rm phys}$ is fixed, lattice time is $t_{\rm phys}/a$. The leading dependence on the spatial refinement and initial-state preparation remains. See [adaptive compression](adaptive_compression.md) and [charged matter](charged_matter.md) for separate extensions.

## Lean formalization and scope

The `Digitization` library ([`Digitization.lean`](../lean/Digitization.lean), registered as target `weak-coupling-digitization` in [`scripts/targets.parquet`](../../../scripts/targets.parquet)) formalizes 71 theorem roots across the three notes (21 concrete $SU(N)$/$SU(N)^M$/$U(N)$ theorems, 36 abstract finite-shell/bounded-operator/measure-space/graph theorems, and 14 parameter/scaling-algebra/combinatorics theorems), together with four nontrivial non-vacuity witnesses (`unitSquare_nonvacuity`, `shellSystem_nonvacuity`, `higgsShellSystem_nonvacuity`, `smoothIBPData_nonvacuity`) in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean). All 71 roots compile with no `sorry`, depend only on the standard Lean axioms `{propext, Classical.choice, Quot.sound}`, pass independent kernel checking on the `leanexport` output (`leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`), and passed an independent Rule 5.2 quantifier-by-quantifier statement audit.

For this note (31 theorem roots):

- **Concrete $SU(N)$ / $SU(N)^M$ theorems (8):**
  - [`MultiLinkForm.lean`](../lean/Digitization/MultiLinkForm.lean): `simultaneous_freezing_uniform`, `complex_simultaneous_freezing_uniform`, `weak_coupling_simultaneous_freezing`, `ground_energy_linear_volume`.
  - [`GaugeGround.lean`](../lean/Digitization/GaugeGround.lean): `gaugeAverage_energy_le`, `physBottom_eq_coreBottom` (equates infima over real `SmoothCoreState`; density of `SmoothCoreState` in `MultiLinkState`/$H^1$ and closed-form ground uniqueness/positivity are not formalized).
  - [`HardWall.lean`](../lean/Digitization/HardWall.lean): `peter_weyl_dim_bound`, `single_link_rank_lower_bound` (Haar cap volume bound; the cap-retention inequality is taken as hypothesis).
- **Abstract finite-shell / bounded-operator / graph theorems (18):**
  - [`AgmonWeight.lean`](../lean/Digitization/AgmonWeight.lean): `ShellSystem.agmon_uniform_bound`, `ShellSystem.joint_electric_tail`, `ShellSystem.single_link_moment_and_excess_tail` (bounds $\|(T_e - R^2) P_{\mathrm{exc}} \varphi\|$ on the shell excess projection $P_{\mathrm{exc}}$, dominating $(T_e - R^2)_+ \varphi$, with $R \ge 0$ for the $F(g(R-g)_+)$ bound and $R \ge 2$ for the $F(gR)$ bound), `card_connected_clusters_le`, `connected_cluster_union_bound`.
  - [`HardWall.lean`](../lean/Digitization/HardWall.lean): `form_projection_optimality`, `hard_wall_form_error`, `hard_wall_duhamel_error`.
  - [`LocalPrediction.lean`](../lean/Digitization/LocalPrediction.lean): `dressed_operator_locality`, `heisenberg_support_cancel`, `lieb_robinson_gronwall`, `weak_duhamel_local_comparison`.
  - [`MagneticFastForward.lean`](../lean/Digitization/MagneticFastForward.lean): `cap_before_sampling_duhamel`, `generator_perturbation_duhamel`, `buffered_full_grid_taylor_agreement`, `full_register_operator_error`, `block_propagator_factorization`, `decoding_closeness_bound`.
- **Parameter / scaling-algebra theorems (5):**
  - [`HardWall.lean`](../lean/Digitization/HardWall.lean): `sufficient_cutoff_radius`.
  - [`LocalPrediction.lean`](../lean/Digitization/LocalPrediction.lean): `local_patch_qubit_budget`, `causal_radius_choice_general`, `causal_radius_choice_gaussian`.
  - [`MagneticFastForward.lean`](../lean/Digitization/MagneticFastForward.lean): `magnetic_fast_forwarding_gate_bound`.

**Unformalized bridges and external hypotheses.** The following remain paper-level or explicit hypotheses: density of `SmoothCoreState` in `MultiLinkState` and $H^1$, heat-kernel positivity improvement / Feynman–Kac / compact resolvent, Peter–Weyl instantiation of `ShellSystem` on unbounded $L^2(SU(N)^M)$ (including tensor-product Casimir shell-shift `V_band` and unbounded-domain differentiation in `weak_duhamel_local_comparison`), operator-level finite-range commutator Duhamel feeding `lieb_robinson_gronwall`, staple Haar averaging feeding `single_link_rank_lower_bound`, and the external circuit primitives of Schmidhuber–Harrow [6] (exact QFT isometry, quadrature, arithmetic), Low–Wiebe [7], and Haah–Hastings–Kothari–Low [8] feeding `magnetic_fast_forwarding_gate_bound`.

**Verification commands:**

```sh
lake build Digitization
lake env lean --root=yang-mills/quantum/lean -DwarningAsError=true yang-mills/quantum/lean/Digitization/StatementAudit.lean
./scripts/verify.sh weak-coupling-digitization
```

**Research note.** Adam Betka directed the research; OpenAI ChatGPT (Grace) developed and drafted the paper-level arguments; the partial Lean formalization under [`yang-mills/quantum/lean/Digitization/`](../lean/Digitization/) verifies the 71 theorem statements listed across the three notes and locked in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean).

## References

[1] J. Kogut and L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*, Phys. Rev. D 11 (1975), 395. [DOI](https://doi.org/10.1103/PhysRevD.11.395).

[2] Y. Tong et al., *Provably accurate simulation of gauge theories and bosonic systems*, Quantum 6 (2022), 816. [arXiv:2110.06942](https://arxiv.org/abs/2110.06942).

[3] D. Fang and Y. Tong, *Improved digitization bounds for U(1) lattice gauge theory via semiclassical analysis*, [arXiv:2611.26720v1](https://arxiv.org/html/2611.26720v1), especially §§4.1–4.4 and Appendix B.

[4] Y. Liang and C. Qian, *Low-energy spectral-window truncation for compact U(1) lattice gauge theory*, [arXiv:2611.14188v3](https://arxiv.org/html/2611.14188v3).

[5] Rhodes, Kreshchuk and Pathak, *Exponential improvements in the simulation of lattice gauge theories using near-optimal techniques*, PRX Quantum 5 (2024), 040347. [DOI](https://doi.org/10.1103/PRXQuantum.5.040347).

[6] A. Schmidhuber and A. Harrow, *Quantum Fourier transforms over unitary groups*, [arXiv:2612.37677v1](https://arxiv.org/html/2612.37677v1).

[7] G. H. Low and N. Wiebe, *Hamiltonian simulation in the interaction picture*, [arXiv:1805.00675](https://arxiv.org/pdf/1805.00675), Lemma 6.

[8] J. Haah, M. Hastings, R. Kothari and G. H. Low, *Quantum algorithm for simulating real time evolution of lattice Hamiltonians*, [arXiv:1801.03922](https://arxiv.org/pdf/1801.03922), Lemma 6.
