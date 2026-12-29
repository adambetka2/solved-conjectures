# Perturbing the Clifford three-torus

29 December 2026 · Analytic candidate · Local sources at `783cd72c`

[Lean status](../conjectures/partial/clifford-torus/PROOF.md) now includes smooth perturbations at the explicit cone immersion and a separate conditional moving-frame theorem. The analytic constructions below remain proposals.

## Question and scope

On [page 5 of Gromov's survey](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=5), the question **after** item 4 asks about perturbations of the standard embedding of the three-torus in seven dimensions. Item 4 itself predicts generic analytic nonexistence in six dimensions when $n=3$. The two questions have different targets.

Write $X(x)=(\cos x_i,\sin x_i)_{i=1}^3$, with periods $2\pi$, $X_0=(X,0)$ and $g_0=I_3$. Write $\Phi(F)=(dF)^T dF$. The proposed conclusions are as follows.

1. In every smooth neighborhood of $X_0$ there is a real analytic embedding $F$ with $\Phi(F)=g_0$ satisfying [RegularFlatTorusImmersion 3 7](../conjectures/partial/gromov-local-embeddings/lean/Gromov/LocalDecomp/Statement.lean#L115). Consequently for every smooth neighborhood of $X_0$, every smooth metric in a sufficiently small smooth neighborhood of $g_0$ has an isometric embedding in that map neighborhood.
2. For every $0\lt r\lt R$ and $\epsilon>0$ there is $\eta>0$ such that a real analytic metric extending holomorphically to $|\operatorname{Im}x_i|\lt R$ with $\|g-g_0\|_R\lt\eta$ has a real analytic isometric embedding $Y$ with $\|Y-X_0\|_r\lt\epsilon$. The norms here are supremum norms on the indicated strips. There is also a proposed version for real analytic metrics small in a finite smooth norm, with no prescribed output strip.

Gromov does not fix a topology in that paragraph. Neither assertion requires analytic dependence on a perturbation parameter. In fact differentiable lifting of every path through $X_0$ fails. For $i\ne j$ the $(i,j)$ entry of $D\Phi_{X_0}V$ is a sum of two periodic derivatives, so it has mean zero. A constant off-diagonal change violates this. The aim is openness at $X_0$ through exact flat embeddings arbitrarily close to it.

The [local embedding project](../conjectures/partial/gromov-local-embeddings/PROOF.md) records a regular flat germ and an analytic torus with a multiplier nonzero on a dense open set. Its perturbation argument needs a single solver covering the entire torus. [Yang and Wang](https://hexagonmath.org/pdf/2610.00690v1) obtain smooth small-image embeddings. Proximity to this particular embedding and analytic regularity are separate requirements. The proposed approach changes the family of flat maps so that the [Gromov 42](../conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md) argument can exclude any residual bad point.

## Translating the cone

**Unchecked route to the analytic targets.** The [fixed-cone proof](../conjectures/partial/clifford-torus/PROOF.md) suggests a way to avoid solving the moving-frame ODE. This section describes the additional argument that still needs formalization. Its conclusions have no Lean status.

Let $a_i+ib_i$ be the weighted phase-rotated circles in the cone calculation, with weights $(6,3,2)/7$. For complex inputs use the separate holomorphic extensions of $a_i,b_i$. Set
$$
U=c+\sum_i a_i,\qquad V=\sum_i b_i,\qquad \rho^2=U^2+V^2 .
$$
Keep the last four output coordinates of the old cone and replace its first three by
$$
\Psi(U,V)=\left(\frac{U^2-V^2}{2\rho},\frac{UV}{\rho},\frac{\sqrt3}{2}\rho\right).
$$
For each fixed strip the two sums are bounded. For sufficiently large real $c$, the binomial series about $\rho/c=1$ defines the positive-real branch uniformly on the closure and on a slightly wider strip. Differentiating gives $d\Psi^T d\Psi=I_2$. Alternatively the radial and angular unit vectors go to $(\cos(2\theta)/2,\sin(2\theta)/2,\sqrt3/2)$ and $(-\sin(2\theta),\cos(2\theta),0)$ on the real slice, then holomorphic continuation gives the identity throughout the strip. The derivative of the translation is zero. The full map stays exactly flat.

Subtract $\Psi(c,0)$ from the first three outputs. By homogeneity, Taylor expansion at $(1,0)$ gives $d\Psi_{(1,0)}(\sum a_i,\sum b_i)+O(1/c)$ uniformly on the wider strip. The two columns of this derivative are orthonormal. A fixed real orthogonal change of the seven outputs therefore takes the limiting six-frame, including the original rotations, to the padded standard one. Cauchy estimates give convergence of all fixed derivatives on narrower strips. Injectivity on the real torus should follow directly from the chord bound for the standard map, $|X(x)-X(y)|\ge (2/\pi)|x-y|$ for principal angle differences, and a smaller bound on the derivative of the error.

**Seed.** Evaluate the old order-eight multiplier on the uncentered, unrotated output at $x=0$. Here $\sum a_i(0)=(6-6/5)/7>0$. Thus the positive branch through this point varies real analytically along all $c\ge0$, even for values where the map elsewhere might be singular. This one scalar analytic function is nonzero at $c=0$ by the existing certificate. It cannot vanish on a final interval. Choose arbitrarily large $c$ with nonzero seed. Apply the eventual output translation and rotation after solving the metric equation, so no invariance of this particular multiplier under rigid motion is needed.

**Regularity on the complex strip.** The cone proof uses $\partial_iU=-b_i,\ \partial_iV=a_i$, the constant distinct nonzero values $a_i^2+b_i^2$, and the nonvanishing of $\rho$. These persist. Recovering $a_i$ by inverting the original rotation now uses $U-c$ in place of $U$. The contracted Hessian of the constant vanishes. The symbol separation proof only uses derivatives of $U,V$, their values and $U^2+V^2\ne0$. At complex points, transfer from enlarged to original jets needs care. If an enlarged multiplier clears the original equations, specializing the extra indeterminates to **any** real constants gives an original multiplier, since the prolonged original rows contain none of those indeterminates. If all original multipliers vanish at a complex jet, evaluating the original variables there consequently leaves a polynomial in finitely many extra variables that vanishes on all real tuples. It is identically zero over $\mathbb C$. This would allow the auxiliary variables to take the desired complex derivative values even when no real-valued retraction can represent them. A nonzero seed excludes a stable prime by holomorphic uniqueness. The remaining intended steps are finite generation of the unit ideal on a narrower strip and analytic inversion as described below.

**Why the translation matters.** For $c=0$ the two signs of the first plane vector have the same cone image. More concretely, with $w=(6,3,2)/7$ take signs $\sigma=(1,-1,-1)$. The function $\sum_i\sigma_i w_i\sqrt{1-w_i^2 t^2}$ has opposite signs at $0$ and $7/6$. At an interior root the two triples of phase-rotated circle points $\pm w_i t+i\sigma_i\sqrt{1-w_i^2 t^2}$ have first rotated coordinate $\pm t$ and identical remaining coordinates. This is an informal double-point calculation for the fixed cone. It does not decide the existence of nearby embeddings.

## A flat family with moving hyperplanes

Put $z_*=X(0)$ and $w=z-z_*$. Take a polynomial covector $u(t)$ on $\mathbb R^6$ and a scalar polynomial $k(t)$. For $z$ near the Clifford torus define $t$ by

$$
t+u(t)w=0.
$$

Choose the coefficients of $u$ so small that $|u(t)w|<1/2$ and $|u'(t)w|<1/2$ on the complex unit disk in $t$, uniformly for $z=X(x)$ on a fixed closed strip wider than the target strip. This is possible on any fixed finite strip. Iteration from zero gives a unique periodic holomorphic branch there. Write $D=1+u'(t)w$.

Starting with orthonormal columns $(A(0),N(0))$ of sizes six and one, integrate

$$
A'=k N u,\qquad N'=-k A u^T,\qquad b'=kNt.
$$

The frame stays orthogonal by the skew coefficient matrix. Over the complex numbers use transpose throughout. Set $B(z)=A(t)w+b(t)$ and $F=B\circ X$. Then

$$
dB=A(t)\,dz,\qquad
F_{ij}=A X_{ij}-\frac{k(t)}{D}N a_i a_j,\qquad
a_i=u(t)X_i,\quad X_i=\partial_iX .
$$

The omitted term in $dB$ is $kN(u(t)w+t)\,dt=0$. Hence $F$ is exactly flat. Choose the initial frame and translation to give the padded inclusion for $k=0$. Shrinking $k$ makes the maps arbitrarily close to $X_0$ on the strip and in every fixed smooth norm on the real torus. A sufficiently small $C^1$ perturbation of the compact embedding is an embedding.

We need three conditions in addition to the size bounds.

* The six coordinate polynomials of $u$ are linearly independent.
* In each coordinate pair of $u$, one polynomial has no zeros on $|t|\le1$. Also $k$ has no zeros there.
* At $x=0$ some polynomial multiplier of the Euclidean metric adjoint is nonzero.

For the first two conditions one can give the six polynomials distinct highest degrees above eight with nonzero leading coefficients and choose small, dominant constants in one of each pair and in $k$. The coefficients through degree eight can still range over a nonempty open set.

### Why the third condition is compatible

The [existing certificate](../conjectures/partial/gromov-local-embeddings/lean/Gromov/LocalDecomp/FlatGermThree.lean#L1692) gives a multiplier of order at most eight nonzero at the origin of the cone example. In the rotated coordinates of that file, the nontrivial part of the ambient bending is

$$
(\rho,\theta)\longmapsto \rho v(\theta),\qquad
v=(\tfrac12\cos 2\theta,\tfrac12\sin 2\theta,\tfrac{\sqrt3}2).
$$

The remaining four directions pass through unchanged. Let $P$ project to that rotated plane and write $Pz_*=\rho_* e_r(\theta_*)$, where $\rho_*>0$ by the weights $6,3,2$ in the first rotated coordinate. Locally put $t=\rho_*\sin(\theta-\theta_*)$ and $u=e_\theta(\theta)^T P$. Then $t=-u z_*$ and $u z=0$. The plane part of $A$ is $v e_r^T+v'e_\theta^T$ where the prime on $v$ here denotes the angle derivative. Its angle derivative is $(v+v'')e_\theta^T$. Thus $N=(v+v'')/\sqrt3$ in the first three outputs and $k=\sqrt3\,d\theta/dt$ give the frame equations. The translation is fixed by the value at $z_*$. This recovers the cone as a germ.

Use the cone's initial frame for the polynomial test. Rigid motions of the output preserve the multiplier condition, since they mix the adjoint equations by a constant invertible matrix and preserve their prolongations. At $w=0$ one has $t=0,D=1$. Implicit differentiation and the frame equations make the eight-jet polynomial in the coefficients through degree eight of $u,k$. The cone germ supplies a nonzero evaluation using its Taylor coefficients. A nonzero real polynomial cannot vanish on the open set allowed above. We may choose $k$ arbitrarily small there and then apply the fixed rigid motion aligning the initial frame and value with $X_0$. This argument uses only the germ of the cone. The cone itself need not lie in the small-coefficient family globally.

## From a bad jet to an involutive prime

This is the proposed link between the two projects. Work with the [Euclidean multiplier ideal](../conjectures/partial/gromov-77-microflexibility/lean/Gromov/UniversalSeed.lean#L110) $I$ in the real polynomial ring $R$ on all map jets $Z^a_\alpha$. The total derivatives raise the corresponding multi-index. Up to invertible rescaling of diagonal slots, the adjoint equations on a symmetric array $E$ are

$$
\sum_{ij}(H^a_{ij}E_{ij}+U^a_j\partial_i E_{ij})=0,\qquad
U^a_j=Z^a_{e_j},\quad H^a_{ij}=Z^a_{e_i+e_j}.
$$

The [row convention](../conjectures/partial/gromov-77-microflexibility/lean/Gromov/Prolong.lean#L34) doubles the diagonal terms. In the [ordered sum](../conjectures/partial/gromov-42-curved-targets/lean/Gromov/Curved/Stack.lean#L21-L27), take the value row for each diagonal slot to be twice its original basis row and leave off-diagonal rows unchanged. This gives exactly the same seven equations. Scaling by two does not change the ideal of coefficients that clear all six value rows using the span of all prolongations.

Suppose all of $I$ vanish at the jet of $F$ at a point $p$ of the complex strip. Adjoin the formal ring $A_0=\mathbb C[[h_1,h_2,h_3]]$ as coefficients, keeping the jet variables independent. On $R'=A_0[Z]$ use the commuting derivations $D_i=\partial_{h_i}+\text{total}_i$. Let $P_0$ be the kernel of evaluation at $h=0,Z=j^\infty F(p)$. The multiplier ideal $I'$ of the same rows over $R'$ lies in $P_0$. Indeed the original prolonged rows have real coefficients, so taking the constant term in $h$ of a clearing identity and then real and imaginary parts gives two original clearing identities.

Take a minimal prime $Q$ over $I'$ inside $P_0$. It cannot be stable under all $D_i$. Otherwise every derivative of the multiplier from the cone test vanishes at $p$ after substitution. Analytic continuation on the connected strip contradicts the nonzero value at the origin.

In $R'[\xi_1,\xi_2,\xi_3]$ take the ideal of polynomials vanishing modulo $Q$ on $(D_i f)_i$ for all $f\in Q$. The project gives the following ingredients.

* [Slice.prime](../conjectures/partial/gromov-42-curved-targets/lean/Gromov/Curved/Slice/Cone.lean#L23) and [Vanishes.bracket](../conjectures/partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalBracket.lean#L72) make this a prime closed under the bracket with $\{\xi_i,f\}=D_if$ for base functions.
* [minor_vanishes](../conjectures/partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalMinor.lean#L49) puts every six-row determinant of the normal and symbol equations in this ideal. The normal coefficients must annihilate $U$ identically before specialization.
* [specialize](../conjectures/partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalValuation.lean#L67) and nonstability give a prime $G$ above it, restricting to $P_0$ and missing some $\xi_i$.

Enlarge the cone ideal to a maximal bracket-closed prime $J\subseteq G$. Apply [bracket_position](../conjectures/partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/BracketPosition.lean#L63) at the fraction point of $G$, using all six commuting derivations $D_i,\partial_{\xi_i}$. It implies that the kernel of the full Taylor map is contained in $J$. In particular

$$
Z^a_\alpha-\partial^\alpha F^a(p+h)\in J
$$

because every horizontal Taylor coefficient of the difference vanishes at the center, and the difference has no symbol dependence. These relations generate the substitution kernel since each polynomial uses finitely many jet variables. This kernel is stable under every derivation. We can now pass to a bracket-closed prime in $A_0[\xi]$ with a nonzero symbol and all specialized minors. This order of operations matters. Merely taking the radical after restricting an arbitrary involutive ideal need not preserve involutivity.

## Excluding every nonzero direction

Write $\mathfrak p$ for this last prime and work in the fraction field of its quotient. The vanishing minors give a nonzero symmetric matrix $E$ satisfying

$$
E\xi=0,\qquad \sum_{ij}F_{ij}E_{ij}=0.
$$

Indeed arbitrary symbol rows give $dF(E\xi)=0$ and $dF$ is isometric. For the normal rows use the rows of the universal polynomial matrix

$$
\det(U^T U) I_7-U\operatorname{adj}(U^TU)U^T .
$$

They annihilate $U$ identically and become the normal projection. All the $F_{ij}$ are normal since the metric is constant. Thus these rows and the symbol rows form a stack with six columns and all maximal minors zero. No choice of a moving normal before specialization is needed.

Pairing with the three mutually orthogonal $A X_{ii}$ and then with $N$ gives

$$
 E_{ii}=0,\qquad
 a_1a_2E_{12}+a_1a_3E_{13}+a_2a_3E_{23}=0.
$$

Here $k/D$ is a unit. The three equations $E\xi=0$ on the off-diagonal entries have determinant $\pm2\xi_1\xi_2\xi_3$. Thus some $\xi_j$ belongs to $\mathfrak p$.

**Key implication.** Whenever $\xi_j\in\mathfrak p$, the bracket makes $\partial_{h_j}$ descend to the quotient and its fraction field, fixing every $\xi_i$. In that field $a_j\ne0$. Indeed if $a_j=0$, then $\partial_{h_j}t=-a_j/D=0$ and differentiating $a_j=0$ gives $u(t)X_{jj}=0$. Together with $u(t)X_j=0$ this kills both polynomials in pair $j$, although one is a unit. Thus $\partial_{h_j}t\ne0$. In characteristic zero $t$ is transcendental over the constants of this derivation, by differentiating a minimal polynomial.

If only $\xi_1$ is nonzero, the only possible nonzero entry above the diagonal is $E_{23}$. But $a_2,a_3$ are both nonzero by the key implication. If $\xi_1,\xi_2$ are nonzero and $\xi_3=0$, then $E_{12}=0$ and $(E_{13},E_{23})$ is a nonzero multiple of $(\xi_2,-\xi_1)$. Thus

$$
\xi_2 u(t) X_1-\xi_1 u(t) X_2=0 .
$$

All coefficients except the powers of $t$ are constants for $\partial_{h_3}$. The six polynomials remain independent over the constant field by their distinct top degrees. This forces both components of $\xi_2 X_1$ to vanish, contradicting $X_1^T X_1=1$. Relabeling covers every case. The candidate therefore predicts **no common zero of the full multiplier ideal** on the chosen strip.

## From multipliers to perturbations

**Smooth case.** Compactness on the real torus gives finitely many multipliers without a common zero. Their sum of squares is another multiplier and is positive everywhere there. Periodicity identifies the local formulas in the angular charts, as in [the cone calculation](../conjectures/partial/gromov-local-embeddings/lean/Gromov/LocalDecomp/TorusThreeSeven.lean#L76). Use [Plan.of_multiplier](../conjectures/partial/gromov-77-microflexibility/lean/Gromov/Plan.lean#L48) and the construction in [regularFlatTorus_of_universal](../conjectures/partial/gromov-local-embeddings/lean/Gromov/LocalDecomp/TorusPerturb.lean#L23) at the finite order required by this particular plan. This targets regularity at some finite order. There is no bound here by the predefined order used in UniversalRegularFlatTorus. The implication [torus_perturbation_of_regular](../conjectures/partial/gromov-local-embeddings/lean/Gromov/LocalDecomp/TorusPerturb.lean#L289) gives smooth openness. First choose $F$ inside the prescribed neighborhood of $X_0$, then choose the output neighborhood around $F$ inside it and small enough for embeddings.

**Analytic case on fixed strips.** Choose the construction on a wider strip and fix $r\lt s\lt R$. Finitely many multipliers $b_j$ have no common zero on the closed strip of width $s$ modulo periods. Taking a sum of squares would be unsafe at complex points. Instead work in the complex unital Banach algebra with norm

$$
\sum_{m\in\mathbb Z^3}|\widehat f(m)| e^{s|m|_1}.
$$

The functions $b_j(F)$ belong by holomorphic extension beyond the closed strip. Each character evaluates the three coordinate exponentials at numbers of moduli in $[e^{-s},e^s]$, using the norms of the generators and their inverses. Laurent polynomials are dense, so this is evaluation on the closed strip. By the [maximal ideal and character correspondence](https://people.math.osu.edu/costin.9/GeneratedByOneElementSeePage21.pdf#page=18), the $b_j(F)$ generate the unit ideal. Choose coefficients $c_j$ with $\sum c_j b_j(F)=1$ and average with conjugate reflection to make them real on the real torus.

For each multiplier the adjoint clearing identity gives a finite differential operator $B_j(Y)$ with $D\Phi_Y B_j(Y)e=b_j(Y)e$ by formal adjunction, including the slot normalizations. This is the identity behind [Plan.right_inverse](../conjectures/partial/gromov-77-microflexibility/lean/Gromov/Plan.lean#L73). For nearby $Y$ put

$$
d(Y)=\sum_j c_j b_j(Y),\qquad
R_Y e=\sum_j B_j(Y)\big(c_j e/d(Y)\big).
$$

The coefficients must go **inside** the operators. Then $D\Phi_Y R_Y e=e$. Fix a finite order $m\ge1$ covering all derivatives of $Y$ in the expanded operators and denominators. On any smaller strip on which $Y$ stays close to $F$ through order $m$, $|d(Y)|\ge1/2$. For a loss $0<\delta<1$ of strip width, product estimates and Cauchy's inequalities give

$$
 \|R_Y e\|_{\rho-\delta,m}\le C\delta^{-L}\|e\|_\rho .
$$

Here the left norm includes derivatives through $m$. First bound the undifferentiated output on the intermediate strip using half the loss for the input derivatives, then apply Cauchy again. The constants are uniform in this neighborhood for $r<\rho\le s$.

Start at $F$, with $e=g-\Phi(Y)$, and add $V=R_Ye$. The new residual is exactly $-(dV)^T dV$. For $\delta_j=a2^{-j}$ with $0<2a<\min(1,s-r)$ the successive residual norms satisfy $e_{j+1}\le A B^j e_j^2$ for constants $A>0,B>1$. Thus $A B^{j+2} e_{j+1}\le(A B^{j+1}e_j)^2$. Small enough $e_0$ makes the sum of the $C\delta_j^{-L}e_j$ as small as required, preserving the neighborhood and giving a holomorphic limit. All operations preserve reality. The initial metric is exactly $g_0$, regardless of how close the initial flat map was chosen to $X_0$.

**Analytic data small only in smooth norms.** First obtain a smooth exact solution $Y$ still in the open finite-jet domain of the real sum-of-squares multiplier $b$. Truncate $Y$ to Fourier modes $|m|_\infty\le N$, obtaining $Y_N$. On the strip of width $1/N$ its derivatives through any fixed order stay uniformly bounded and converge to those of $Y$ evaluated at the real part, by rapid Fourier decay and the bound $e^3$ for the retained exponentials. Thus $b(Y_N)$ stays away from zero. The residual $g-\Phi(Y_N)$ is $O(N^{-M})$ in that strip for every $M$. Indeed its modes up to $2N$ have this bound in absolute sum by smooth convergence on the real torus and the factor $e^6$. Higher modes are just the analytic tail of $g$. Apply the same iteration with $b$ alone and $a=1/(4N)$. All losses in the initial smallness requirement are polynomial in $N$. The output strip can now depend on $g$.

## Review status

The source predicates and their smooth quantifiers received a separate statement-only reading. Five supporting files were rerun locally with Lean, using the existing dependency build. They were ConormalMinor, ConormalValuation, BracketPosition, FlatGermThree and TorusPerturb. Axiom checks on the ten linked declarations for the prime, bracket, specialization, minors, Taylor contraction, the two cone tests, the two Plan results and torus perturbation returned only propext, Classical.choice and Quot.sound. The subsequent Lean work checked the real multiplier argument using auxiliary jets and gave a separate unequal-weight argument for the fixed cone. The moving-frame construction and analytic extension remain unchecked. There is no priority claim.

[JetPrime.lean](../conjectures/partial/clifford-torus/lean/CliffordTorus/JetPrime.lean) gives the specialization implication in an enlarged jet ring. The Lean proof checks the extended row system, diagonal normalization and Taylor contraction. Realization of the cone jet by a moving polynomial frame is still a separate target. The last two analytic steps require additional formalization beyond the smooth solver.

The prior-work screen included the survey, OpenAlex and Semantic Scholar citations of DOI 10.1090/bull/1551, arXiv, Zenodo, HAL, indexed Preprints.org results, public problem registries and GitHub searches. It did not locate a treatment of this precise perturbation question. Coverage was incomplete, including direct Preprints.org access and a DataCite timeout. The smooth existence result mentioned above gives no local proximity assertion to the prescribed Clifford embedding in its main statement.
