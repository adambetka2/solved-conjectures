# Coupling-scaled Wilson propagation

**Analytical argument.** The exact operator-domain identities and the two scaled local inequalities have been separately kernel-checked on the actual pure $SU(N)$ Wilson Hamiltonian during development, using standard Lean axioms only. Repository-integrated verification is tracked separately; this note does not assert a Lean-verified final propagation theorem or a coupled-QCD gate-resource theorem.

In lattice units consider $H=\kappa\sum C_e+J\sum W_p+F(U)$ on the untruncated link Hilbert space, with $\kappa=c_e g^2,\ J=c_m g^{-2}$ and $g\le g_0$; $F$ is the local bounded quadratic Wilson matter hopping/mass term when present. Let $D_{ei}$ be skew-adjoint invariant axes, commuting with the electric Casimir, and take $D_i U=T_iU$ in the left convention, with fixed skew-Hermitian generators. Use the full Hilbert space for intermediate color/link derivatives and restrict the final gauge-invariant observations to the physical sector. Let $B$ be a bounded even local observable with bounded first axis commutators and appropriate full Hamiltonian-domain preservation; smooth multiplication observables with twice witnessed derivatives are the actual formalized class in the pure theory.

## Exact cancellation

Write $A_t=e^{itH}Be^{-itH}$. For a color link matrix $U$, multiplication by $U$ and its inverse preserve the full Hamiltonian domain. There
$$
[H,U]=K U,\qquad K=\kappa\sum_i(T_i^2-2T_iD_i).
$$
This follows from the actual first and second link derivatives and product rule; the multiplication potential and matter commute with the scalar link entries. The inverse satisfies $[H,U^{-1}]=-U^{-1}K$. Thus the kinetic contribution to the co-moving conjugation residual cancels before any operator norm is taken. In particular its strong derivative has source $i[ K,A_t]$ conjugated by the actual color link and real-time unitaries, and
$$
[K,A_t]=-2\kappa\sum_i T_i[D_i,A_t].
$$
The right convention gives the equivalent identity for $ [B,U(t)]U(t)^*$; its derivative has source $iU(t)[B,K(t)]U(t)^*$.

To handle the unbounded axes, let $R_s$ be the actual one-link Haar translation group. Its full Hamiltonian covariance is exact: the electric part commutes and $[H,R_s]=VR_s-R_sV$ with $V$ the bounded smooth multiplication potential. Its strong Duhamel formula extends from the dense Hamiltonian domain. Dividing by $s$, the actual force quotient converges in operator norm after factoring the strongly continuous translation, since the finite-dimensional Wilson word has continuous witnessed derivatives. A uniformly bounded integrand and dominated Bochner convergence give on the genuine form-domain vectors
$$
e^{itH}D_i e^{-itH}-D_i=\int_0^t e^{isH}(-iD_iV)e^{-isH}\,ds .
$$
This identity proves the transported axis difference has a bounded extension, and yields $[D_i,A_t]$ as its initial evolved commutator plus a bounded force-commutator integral. No norm differentiability of the unbounded electric generators is used. Combining the actual kinetic identity, strong color product differentiation on the full domain, strong-derivative envelope and density gives the conjugation-residual integral bound. In the formalized pure-theory normalization and entrywise color norm, the two inequalities have finite coefficients depending on the fixed group/generators and plaquette incidence only.

## Scaled propagation

Set $X_e=g^{-1}\|U_e^{-1}A_tU_e-A_t\|$ using the color-amplified norm, $Y_{ei}=g\|[D_{ei},A_t]\|$. The exact cancellation bounds $X$ by its initial value plus a constant times the time integral of adjacent $Y$ on the same link. The actual derivative of $W_p$ is a finite sum of signed Wilson words with generator insertions; only plaquettes incident to the differentiated link contribute. Telescoping their multiplication commutators, including inverse links using $[A,U^{-1}]=-U^{-1}[A,U]U^{-1}$, bounds the force commutator by a fixed sum of neighboring link residuals. After scaling the coefficient is $gJg= c_m$ and the kinetic coefficient is $\kappa/g^2=c_e$. Thus the two graph-local integral inequalities have coefficients independent of $g$ and lattice volume.

For Wilson quadratic fermions add $Z_x=\sum_i\|[A_t,c_{x,i}]\|+\|[A_t,c_{x,i}^*]\|$. The CAR evolution is local, with bounded hopping matrices linear in the neighboring link, so its commutator bound adds finite-range $Z$ and $gX$ terms; force contributions from matter add $gZ$ and $g^2X$. These coefficients stay bounded for $g\le g_0$. This extension is paper-level only.

Let $M_0$ bound the initial scaled commutators, supported on the observation region $S$. On a bounded-degree incidence graph iterate the nonnegative integral inequalities with a crude continuous upper envelope on $[0,T]$. Each Picard iteration bounds the original functions; the remainder is bounded by a constant times $(CT)^n/n!$ and tends to zero. This argument does not require the raw operator-norm functions to be norm-continuous. Exponential graph weights then yield
$$
X_e(t)+\sum_iY_{ei}(t)+Z_e(t)
\le C M_0 \exp(v_\mu |t|-\mu\,\operatorname{dist}(e,S)).
$$
The constants in the propagation velocity are independent of $g$. Negative times follow by reversal.

Retain only magnetic and even matter terms inside a radius $R$ neighborhood, keeping all onsite electric terms. The difference of the Heisenberg evolutions is the Duhamel integral of the omitted finite-range bounded terms against the truncated evolution. Summing exponential shells gives
$$
\|\tau_t(B)-\tau_t^{(R)}(B)\|
\le C_\mu |S|\,M_0(1+g^{-1})\,e^{v_\mu |t|-\mu R/2}.
$$
For a pure smooth scalar multiplication observation with fixed derivatives $M_0=O(g)$; more general observations may have a coupling-dependent prefactor, so this is not a uniform fixed-lattice radius for arbitrary bounded readouts. At physical time $t_{\rm phys}=at$ and physical radius $aR$, a fixed buffer larger than the corresponding velocity times the time yields exponential smallness in $1/a$ for subexponential $M_0/g$. This is a locality estimate, not the assertion that the number of links, memory or gates in that physical region stays bounded.

Generic locality and commutativity-graph estimates are established methods; the relevant difference here is the cancellation with the actual unbounded invariant group-axis kinetic term. The [coupling-dependent Kogut–Susskind locality comparison](https://arivero.github.io/navstokgap/notes/lieb-robinson-kogut-susskind.html) is not used as a proof of these identities.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
