# Microscopic QCD capacity

**Analytical result; not Lean-verified.** Consider the untruncated Hamiltonian of spatially periodic $3+1$-dimensional $SU(3)$ lattice gauge theory with dynamical Wilson or staggered fermions. The result is a simultaneous accuracy/refinement lower bound for arbitrary coherent encodings, distinct from a continuum physical state count.

## Model and vacuum energy

Let the spatial lattice have $n^3=V$ sites, $n\ge4$ (even for staggered fields), spacing $a$, and physical side $L=na$. Write
$$
H_a=a^{-1}\left(c_e g^2\sum_e C_e+c_m g^{-2}W\right)+H_f(U),
\quad W=\sum_p v(U_p),\quad v(u)=1-\operatorname{Re}\operatorname{tr}u/3.
$$
Here $c_e,c_m>0$ are fixed normalization constants, $C_e$ is the group Casimir, and $H_f$ is the actual gauge-covariant fermionic hopping and mass Hamiltonian in the finite Fock space. A fixed number of flavors, bounded dimensionless bare masses and norm-one CAR operators give $\|H_f\|\le CV/a$. Identity counterterms have no effect on relative energy. Work in the full Gauss-invariant space. The same proof applies to a closed reducing sector for $H_a$ invariant under translations of the chosen period, containing a constant gauge wave tensored with an onsite color-singlet product vector and preserved by all smooth scalar gauge-invariant multiplication operators. In the full space this preservation follows from $f(U^h)=f(U)$, since multiplication by $f$ then commutes with every gauge transformation on the gauge–Fock space. Let $E_0$ be its bottom, $A=H_a-E_0$, and take a normalized ground vector $\Omega$ which is an eigenvector of translations; a fixed staggered sublattice period is allowed. The bottom is attained by compact resolvent. No positivity or uniqueness of the gauge-dependent Fock vector is assumed.

The extension to a sector specified only by the presence of the product vector remains open here. For instance, translation-invariant product data lie in the zero-momentum sector. Multiplication by a single nonconstant plaquette function generally takes them out of that sector because a translation moves the plaquette. A bound on the high-energy tail inside that sector cannot account for this loss.

We claim $-CV/a\le E_0\le CV/a$ when $\log(1/g)\le CV$. The lower bound is immediate. For the upper use the scalar gauge-invariant trial $f_t(U)=Z(t)^{-1/2}\exp(-tW/2)$ with $t=g^{-2}$ and $Z(t)=\int e^{-tW}\,dU$, tensored with a fixed onsite color singlet.

Here are the needed elementary axial Haar bounds ($k=\dim SU(3)=8$). A maximal tree leaves $2V+1$ non-tree links. Restrict their coordinates to a ball of radius $c/\sqrt t$; telescoping each plaquette gives $W\le CV/t$. Hence $Z(t)\ge e^{-CV}t^{-k(2V+1)/2}$. For the upper bound select $2(V-1)$ plaquettes with successive independent integrations. To see the count, designate a bottom two-dimensional slice with $V_b=n^2$ sites. Use wrapping vertical plaquettes on a spanning tree of the bottom slice, integrating the wrapping vertical links from leaves toward the root ($V_b-1$ integrations). Then integrate the horizontal links of successive higher slices in reverse height order using the vertical plaquettes to the preceding slice ($2(V-V_b)$ integrations). Finally repeat the same construction within the bottom slice (giving $V_b-1$). At each elimination the selected plaquette has one remaining integrated factor and its integral is independent of every other factor by Haar invariance; the remaining nonnegative plaquette potentials can be dropped. Thus $Z(t/2)\le(Ct^{-k/2})^{2V-2}$ by the compact quadratic Haar integral. The resulting bound on the tilted expectation is
$$
\mathbb E_t W\le (2/t)\log(Z(t/2)/Z(t))\le CVg^2.
$$
The first inequality follows by Jensen applied to $e^{tW/2}$ in the $t$-tilted measure. Pointwise $\sum_e|\nabla_eW|^2\le CW$, since incidence is bounded and $|\nabla v|^2\le Cv$. The trial electric expectation is therefore $O(V/a)$, as are the magnetic and matter contributions. This proves the claimed upper bound.

Since the gauge terms are nonnegative, the actual ground vector satisfies
$$
\sum_e\int\|\nabla_e\Omega\|^2\,dU\le CV/g^2,\qquad
\sum_p\langle v(U_p)\rangle_\Omega\le CVg^2 .
$$
Translation symmetry yields the corresponding bounds $C/g^2$ and $Cg^2$ for each link and plaquette (constants accommodate the finite translation orbits). Its gauge marginal $\|\Omega(U)\|_{\rm Fock}^2$ is gauge invariant. In particular the [original-link streaming theorem](vacuum_streaming.md) applies to actual QCD with dynamical quarks, even if the fermion registers are interleaved arbitrarily with the gauge links.

## A spectral lower bound for the coupled Hamiltonian

For sufficiently small $g$ satisfying the preceding hypotheses there are constants $c,C_0>0$ independent of $a,V,g$ such that
$$
\boxed{\log N_a(E)\ge c\min(V,aE),\qquad E\ge C_0/a,}
\quad N_a(E)=\operatorname{rank}{\bf1}_{[0,E]}(A).
$$
This estimate concerns the full physical spectral subspace; it is not restricted to original-link encoding.

Select $M\le c_1 V$ vertex-disjoint plaquettes $p_i$, and on each distinguish one link $e_i$. Take a central radial function $R$ on the group which equals geodesic distance to identity on a small ball, is smooth away from the identity, and extends smoothly to a constant outside a slightly bigger ball with bounded gradient. Let $\chi$ be a smooth central cutoff to the small ball, identically one near identity. Put $B_i={\bf1}_{\cos(K R(U_{p_i})/g)\ge0}$, with $K$ a sufficiently large fixed number.

### Conditional anti-concentration

Condition on all gauge links except $e_i$; call the conditioned variables $y$. Changing the remaining link to the plaquette product $P$ is a Haar isometry. The conditional density is $p_y(P)=\|\Omega(P,y)\|^2/\int\|\Omega(P',y)\|^2\,dP'$, with the Fock norm inside. Let $T_y=\int\|\nabla_P\Omega(P,y)\|^2/\int\|\Omega(P',y)\|^2$. The zero-denominator sets have zero marginal measure. Then
$$
\int|\nabla p_y|\le2\sqrt{T_y},\qquad
\mathbb E_y T_y\le C/g^2.
$$
The local Hardy inequality in dimension eight gives $\int\chi p_y/R^2\le C(T_y+1)$: use the Euclidean Hardy inequality with an enlarged smooth cutoff in exponential coordinates and the comparable Haar metric and density. It applies componentwise to the conditional Fock vector. In particular $\int\chi p_y/R\le C\sqrt{T_y+1}$.

For a bounded periodic zero-mean function $h$ let $J$ be its bounded periodic primitive. On the cutoff ball $|\nabla R|^2=1$ and $|\Delta R|\le C(1+1/R)$; integration by parts gives
$$
\int\chi h(KR/g)p_y
=-(g/K)\int J(KR/g)\operatorname{div}(\chi p_y\nabla R).
$$
The right side is bounded by $Cg\sqrt{T_y+1}/K$. The formula follows first by cutoff and regularization, then the Hardy estimate permits removing the cutoff at identity. The omitted marginal mass from $1-\chi$ is bounded by $Cg^2$ using magnetic concentration. Apply the estimate to the zero-centered sign of the cosine and to the zero-centered indicator of $|\cos|\le\delta$. After averaging $y$,
$$
\mathbb E_y|\Pr(B_i=1\mid y)-1/2|\le C/K+Cg^2,\qquad
\Pr(|\cos(KR/g)|\le\delta)\le C\delta+C/K+Cg^2.
$$
The selected links are in disjoint plaquettes; conditioning on the other links determines all the other bits. The entropy chain rule and the linear lower bound for binary entropy therefore give $H(B_1,\ldots,B_M)\ge c_2M$, with $c_2$ close to $\log 2$ when $K$ is large and $g$ small.

### Physical measurement and energy cost

Choose smooth real functions $f_{i,0},f_{i,1}$ of the radial cosine, with $f_{i,0}^2+f_{i,1}^2=1$, transitioning only in $|\cos|\le\delta$. One construction uses cosine and sine of $\pi/2$ times a smooth transition from zero to one. The radial cosine is smooth at the origin since it is an even analytic function of the normal-coordinate radius. All multipliers are scalar and gauge invariant. For the outcome array $o$ let $f_o=\prod_i f_{i,o_i}$. In particular $f_o\Omega$ and $f_o^2\Omega$ belong to the chosen sector by the multiplier hypothesis. Both are in the form domain by the product rule on the compact configuration space. The postmeasurement ensemble consists of $f_o\Omega/\|f_o\Omega\|$, with probability $\|f_o\Omega\|^2$. Measuring the configuration afterwards gives a joint coupling of outcomes $O$ and bits $B$; each mismatch probability is at most $\eta=C\delta+C/K+Cg^2$, which can be made arbitrarily small. The entropy chain rule gives $H(O)\ge H(B)-Mh_2(\eta)$.

Testing the ground-state form equation against $f_o^2\Omega$ and using scalar multiplication, the derivative cross terms cancel exactly:
$$
\sum_o\langle f_o\Omega,A f_o\Omega\rangle
= (c_e g^2/a)\int\|\Omega\|^2\sum_o|\nabla f_o|^2
= (c_e g^2/a)\sum_{i,b}\int\|\Omega\|^2|\nabla f_{i,b}|^2
\le CM/a .
$$
The second equality follows from the partition-of-squares identity, including $\sum_b f_{i,b}\nabla f_{i,b}=0$. The bound uses the four link derivatives of a plaquette and the factor $K/g$. Both the magnetic and fermionic Hamiltonians commute with the scalar multiplier. No scalar positive ground state is needed.

Project each ensemble member onto the spectral window $[0,\Lambda]$, redirect failure probability to $\Omega$, and keep its classical outcome label. If its mean excitation is $E_o$, the trace-distance change is at most $\sqrt{E_o/\Lambda}+E_o/\Lambda$ by [coherent capacity](coherent_capacity.md). The average change is at most $\sqrt{CM/(a\Lambda)}+CM/(a\Lambda)$. Take $\Lambda=C_1 M/a$ with $C_1$ sufficiently large so this is at most $\eta'$. The outcome distribution is unchanged and the measured bits after the redirect have mismatch probabilities at most $\eta+\eta'$. Fano's inequality gives mutual information at least $H(O)-Mh_2(\eta+\eta')\ge cM$. By Holevo's bound it is at most $\log N_a(\Lambda)$. Take $M=\min(\lfloor aE/C_1\rfloor,\lfloor c_1V\rfloor)$ for $E\ge C_0/a$; increasing $C_0$ absorbs rounding. This proves the bound.

At higher excitation a direct spin-network trial is useful. On $M\asymp V$ disjoint plaquettes choose normalized irreducible characters with highest weights $p,q\in[0,J]\cap\mathbb Z$. Their products are orthonormal by successive Haar integrations, are gauge invariant, and have total Casimir at most $CMJ^2$. Tensor with the specified onsite singlet. Each product is obtained by a smooth gauge-invariant multiplier applied to the constant trial vector, so the entire trial span lies in the same sector. Boundedness of $W$ and $H_f$ and the ground-energy lower bound give maximum relative quadratic energy $CV(g^2J^2+g^{-2}+1)/a$. Minmax, with $J\asymp g^{-2}$, gives
$$
\log N_a(CV/(ag^2))\ge cV\log(1/g).
$$

## Information-cost consequence

Apply the reference-coherence lower bound in [coherent capacity](coherent_capacity.md) at $p=4\epsilon^2$. For any coherent encoding preserving every state of mean physical excitation at most $E$ together with its reference,
$$
q_{\min}(E,\epsilon;a)\ge c\min(V,aE/\epsilon^2)-O(1)
\quad\text{when}\quad E/(4\epsilon^2)\ge C_0/a
$$
for $0<\epsilon<1/4$, with adjusted constants away from the trivial rank-one case. Thus on the crossover $\epsilon\lesssim\sqrt{Ea^4/L^3}$, the necessary quantum memory is $\Omega((L/a)^3)$; at the finer accuracy $\epsilon\lesssim g\sqrt{Ea^4/L^3}$ it is $\Omega((L/a)^3\log(1/g))$. These obstructions apply even to gauge-reduced coherent encodings and unlimited classical computation, without a quantum bypass.

At fixed $E,\epsilon,L$ as $a\to0$, the microscopic lower bound becomes vacuous. It is not a continuum capacity law, and gives no constructive upper bound. The distinction between fixed physical accuracy and simultaneous arbitrarily high accuracy is necessary.

## Related work

[Quantum Simulation of QCD in Axial Gauge](https://arxiv.org/abs/2608.16783) treats 3+1-dimensional Hamiltonian QCD with dynamical fermions and lattice-volume dependent simulation resources. The statements above concern necessary coherent information resources, and do not replace such constructive algorithms. The finite Haar-volume and information-theoretic ingredients are standard; no publication priority is asserted.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
