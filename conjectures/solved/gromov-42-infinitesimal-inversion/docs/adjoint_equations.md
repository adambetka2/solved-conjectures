# Universal adjoint equations

See the [statement and notation](../PROOF.md#statement).

Assume $n>0$. We first explain what a failure would imply for the universal adjoint equations. The argument will produce a nonzero characteristic direction twice. The first construction excludes any moving component. The second detects a direction even when the remaining differential system has finite rank over its generic point.

### 1. Universal multipliers

Write $`\Phi(f)=f^*h`$, $U_i=\partial_i f$, $H_{ij}=\partial_i\partial_j f+\Gamma(f)(U_i,U_j)$ and $w=h(f)V$ in coordinates. The connection is Levi-Civita. Then
```math
D\Phi_f[V]_{ij}=\partial_i(U_j\cdot w)+\partial_j(U_i\cdot w)-2H_{ij}\cdot w .
```
In particular this incorporates the variation of $h(f)$ with $f$. After pairing with a symmetric tensor density $y$ and removing a common factor $-2$, the formal adjoint has rows
```math
E_r(y)=\sum_{i,j}\big(H^r_{ij}y_{ij}+U^r_j\partial_i y_{ij}\big),\qquad 1\le r\le q.
```

Use the [real polynomial ring](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalAmbient.lean) $R$ in all formal map jets and all target connection jets. The commuting horizontal derivations $D_i$ shift the map jets and act on connection jets by the chain rule. In the free row module indexed by a symmetric slot and a derivative multi-index, $L_i$ differentiates coefficients and shifts the derivative of the unknown. Let $W_0$ be the span over $R$ of all prolongations of the $E_r$, including the original rows. For any prolongation-stable submodule $W$ let
```math
A(W)=\{a\in R: a e_\sigma\in W\ \text{for every value row }e_\sigma\},\qquad I=A(W_0).
```
Here $e_\sigma$ is the row reading the value in the symmetric slot $\sigma$, with derivative order zero. The [row and multiplier definitions](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalSystem.lean) use unordered pairs for the slots and sum over ordered $i,j$.

The required algebraic assertion is

$$
P\supseteq I,\quad P\text{ prime}
\quad\Longrightarrow\quad
\exists F_1,\ldots,F_{n+1}\in P,\ t_1,\ldots,t_{n+1}\quad
\det(\partial_{t_j} F_i)\notin P,
$$

where the $t_j$ are **positive-order map-jet variables**. We prove the triangular form [`Ambient.Tests`](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalBudget.lean), with the entries above the diagonal in $P$ and all diagonal entries outside $P$.

Here is why it suffices. By [`Ambient.finite_of`](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalCodimension.lean) there are finitely many multipliers and finitely many tests covering their common zero locus. Otherwise an ultrafilter limit of counterexample primes to the finite lists contradicts the assertion, since each test is a finite collection of membership and nonmembership conditions. Sum the squares of the chosen multipliers to get one multiplier $b$. Over the reals it has exactly that common zero locus.

Let $E$ denote the operator with rows $E_r$. The identities expressing $b e_\sigma$ in terms of prolonged rows give a differential operator $B$ with $`BE=b\,\mathrm{id}`$. Pair symmetric tensors using the sum over ordered $i,j$, so an off-diagonal slot has weight two. With the corresponding formal adjoints, $`E^\dagger B^\dagger=b\,\mathrm{id}`$ and $D\Phi_f[V]=-2 E^\dagger w$. Hence on $b\ne0$ take
```math
w=-\tfrac12 B^\dagger(g/b),\qquad V=h(f)^{-1}w .
```
Division precedes application of $B^\dagger$, so the formula differentiates the reciprocal when necessary. Raising the target index is smooth by nondegeneracy. All identities use finitely many jets, yielding common finite orders. See the [adjoint](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/UniformAdjoint.lean), [formula](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/UniformFormula.lean) and [solver](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/UniformSolver.lean).

A test has codimension $n+1$ in the map-jet directions even with the connection prescribed. Indeed the selected variations fix the map value, hence fix the substituted target connection jets at that point. Finite-dimensional perturbations realizing the jets make such regular zero sets avoidable on an $n$-dimensional domain. [`Conormal.of_tests`](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/UniformManifold.lean) applies this density argument and passes to manifolds. Locally finite compact chart pieces give Whitney openness and allow the perturbations for density. Local inverses are applied to a partition of the **input** tensor, so differentiating the sum of the resulting vector fields recovers the sum of the inputs.

### 2. A forbidden ray

Suppose now that $P\supseteq I$ is prime and fails the triangular test. On $R[\zeta_1,\ldots,\zeta_n]$ use the bracket
```math
\{F,G\}=\sum_i (\partial_{\zeta_i} F\,D_i G-\partial_{\zeta_i} G\,D_i F).
```
A prime is involutive if the bracket of any two of its elements belongs to it. For $c,d\in R^q$ with $\sum_r c_r U^r_j=0$ identically for each $j$, form the row on symmetric arrays
```math
y\longmapsto
\sum_{r,i,j}\left(c_r H^r_{ij}+d_r U^r_j\zeta_i\right)y_{ij}.
```
The [normal minors](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalMinor.lean) are the determinants of $s$ such rows. The relations on $c$ are imposed in $R$ before any specialization.

**Exclusion.** No involutive prime containing all those minors can vanish on the entire ray $\lambda\xi$, $\xi\ne0$, over any field point $p:R\to K$ with $\ker p\subseteq P$. This is [`no_cone_below`](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/PhaseExclusion.lean).

To see why specialization is allowed, dominate the local ring at $P/\ker p$ by a valuation ring in $K$. Normalize the ray so that the coordinates are integral and one is a unit. Reducing gives a prime $G$ at a nonzero direction with base exactly $P$. The proposed involutive prime lies inside $G$. Choose a maximal involutive prime $Z$ between it and $G$.

The [Taylor contraction theorem](../../../partial/gromov-42-smooth-targets/docs/bracket_position.md) gives a field point of the full Taylor series ring at $G$ whose composition with Taylor expansion has kernel $Z$. On base coefficients only the horizontal derivatives occur. If the horizontal variables all vanish under this field point, the base of $Z$ is $P$. Otherwise [Taylor freedom](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Slice/Cost.lean) shows that the base still fails the test. In either case the base $B$ is [bounded](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/ConormalDetect.lean). This means there is an order above which every map-jet partial derivative of every element of $B$ still belongs to $B$. Otherwise one could successively choose $n+1$ pivots beyond the orders used so far. A [surviving normal minor](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Degeneration/Moving.lean) restricts the symbol variables over this base. But the [degeneration theorem](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Degeneration/Projection.lean) forces the base of such a nonzero involutive prime to have unboundedly many independent conditions. The contradiction in that theorem uses [a Taylor displacement preserving the entire prime](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Degeneration/Same.lean), possible because of the surviving symbol dependence. At the displaced point horizontal freedom gives the hypotheses of [the strict drop in nullity](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Coisotropic/Jump.lean). Vanishing of the minors gives positive nullity there. The unchanged prime would force this nullity to be strictly smaller than itself. This proves exclusion.

The dimension estimate used here, $q\ge2n$, follows from $q>s$ for all $n>0$.

### 3. From an arbitrary failed prime to a stationary system

Choose a maximal $W\supseteq W_0$ closed under all $L_i$ with $A(W)\subseteq P$. A chain union is admissible since there are finitely many value rows. The [maximal system argument](../../../partial/gromov-42-smooth-targets/docs/simple_systems.md) shows that $Q=\sqrt{A(W)}$ is prime. In fact one can saturate at any minimal prime over $A(W)$ below $P$ without losing admissibility, so maximality already enforces this saturation.

The conormal cone at $Q$ is defined by polynomials vanishing on all $(D_i f)_i$ modulo $Q$ for $f\in Q$. Its ideal is prime and involutive and contains the normal minors by the conormal multiplier calculation, which applies to every such $W$. If a derivative $D_i f$ escaped $Q$, evaluation on its gradient would give a nonzero direction over $\mathop{\mathrm{Frac}}(R/Q)$. Scaling $f$ by constants gives the whole ray by polynomial identity. This contradicts Step 2. Hence $Q$ is stable under every $D_i$.

Moreover $Q$ lies strictly inside the differential core of $P$. The core is the kernel of horizontal Taylor expansion at $P$ and still fails the test. The [minimal component theorem](../../../partial/gromov-42-curved-targets/lean/Gromov/Curved/Extension/Unbounded.lean) gives unboundedly many independent map conditions at $Q$. This proves strictness.

Let $K=\mathop{\mathrm{Frac}}(R/Q)$ with its induced derivations. Take the associated graded module of the original adjoint system over this differential field, filtered by order of the unknown. The annihilator in $K[\zeta]$ is homogeneous. The [symbol argument](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/SymbolField.lean) uses the [Noetherian involutivity theorem](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Remaining/NoetherianGabber.lean) for its radical and contracts to $R[\zeta]$. Every normal minor belongs to the contracted radical. If some symbol variable had no power in the annihilator, a field point of the symbol support would have a nonzero coordinate. Homogeneity gives an entire ray there. A minimal prime of the contracted radical below the ray ideal is involutive, contradicting Step 2 again.

Consequently all sufficiently high monomials kill the graded module. Lifting and eliminating their leading terms gives a [finite-dimensional row quotient](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/FiniteRows.lean) also for the extension of $W$. At least one value row is outside $W$, since otherwise $1\in A(W)\subseteq P$. As $Q$ is now stable, [`stable_case`](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/SimpleSystem.lean) says that the annihilator of each nonzero class modulo $W$ is exactly $Q$. The quotient is therefore torsion-free over $R/Q$ and the chosen value row survives passage to $K$. This is the contraction used in [`positive_frame`](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/RowFrame.lean).

Choosing a basis of the quotient over $K$ yields a map $Y$ from rows to $K^d$, $d>0$, linear over the coefficient map $p:R\to K$, with
```math
Y(W)=0,\qquad Y(L_i w)=D_i Y(w)+ A_iY(w).
```
Indeed, on this quotient the difference between prolongation and coordinatewise differentiation is $K$-linear by the product rule, giving $A_i$. The vectors $y_u$ given by all words of prolongations on value rows span $K^d$ because each single derivative row arises from such a word.

### 4. A valuation detecting this system

For each stable ideal $J$ with $Q\subsetneq J\subseteq P$, adjoining all $J$-multiples of rows strictly enlarges $W$. By maximality some $b\notin P$ clears the value rows in this enlarged system. Differentiating shows that a power of $b$ clears each word. Therefore, for a valuation centered at $J$, every $p$-linear scalar map killing $W$ and integral on all words must reduce to zero on all words. Indeed the $J$-multiples reduce to zero and $b$ is a unit.

Clear finitely many denominators of the $A_i$, the value vectors and the reciprocal of one nonzero word coordinate. Their product $f\notin Q$ must lie in every stable prime $J$ strictly above $Q$ and below or equal to $P$. Otherwise the differential local ring at $J/Q$ contains all word coordinates by induction, with the selected coordinate a unit. A valuation dominating it contradicts the preceding observation.

The differential core of $P$ is one of these stable primes, so it contains $f$. Choose a minimal stable prime $J$ above $Q+(f)$ inside this core, using intersections of descending chains. The [valuation construction](../../../partial/gromov-42-smooth-targets/docs/valued_cones.md) gives a differential point centered there whose kernel contains $Q$ and avoids $f$. By the choice of $f$ the kernel is exactly $Q$. Its field is the fraction field of its image. We now have a [stationary frame](../../../partial/gromov-42-smooth-targets/docs/stationary_frame.md) with $|D_i x|\le |x|$ and center $J$ strictly above $Q$. These bounds persist upon passage to an algebraic closure.

### 5. A characteristic direction from a finite frame

The [weighted frame argument](../../../partial/gromov-42-smooth-targets/docs/weighted_frame.md) supplies a basis and a scale $t$ with $0<|t|<1$. In this basis all the columns $Z_u=t^{|u|}y_u$ are integral, some are the standard axes, and at least one of length $N\ge d$ has a unit entry. To obtain the scale, choose $N$ so words shorter than $N$ already span. Maximize $|t|\le1$ subject to the length-$`N`$ columns being integral in a basis of shorter weighted columns. The inequalities for each basis have positive exponents $N-|u|$, hence attained thresholds. A maximal determinant basis makes the short columns integral as well. If the threshold is less than one, some length-$`N`$ inequality is tight.

In the new frame put $B_i=t A_i$. The recurrence
```math
Z_{iu}=tD_iZ_u+B_i Z_u-|u|(D_i t)Z_u
```
at the short axes shows the $B_i$ are integral. It then bounds every column. If $|t|=1$, the unscaled coordinates violate Step 4 because some are units. Thus the threshold is indeed less than one.

Write a bar for reduction in an algebraic closure of the residue field and $\delta_i$ for the descended derivations. Then $z_u=\overline{Z_u}$ and $C_i=\overline{B_i}$ satisfy $z_{iu}=C_i z_u$. Commuting prolongations yield flatness, and with $a_i=D_i t/t$ it says
```math
[B_i,B_j]=t O_{ij},\quad O_{ij}=D_jB_i-a_jB_i-D_iB_j+a_iB_j.
```
Hence the $C_i$ commute. The surviving product of length at least $d$ produces a common left eigenvector $v\ne0$, $vC_i=\xi_i v$, with $\xi\ne0$. Indeed either some factor acts invertibly on the current invariant image, or each step decreases dimension and the product vanishes.

To control derivatives of the eigenvalues, expand $[B_i^{m+1},B_j]$, multiply by $B_j^b$, take the trace and cancel the nonzero factor $t$ before reducing. After reduction the $m+1$ summands agree, so
```math
\mathop{\mathrm{tr}}(C_i^m C_j^b\overline{O_{ij}})=0 .
```
This holds with the powers replaced by arbitrary polynomials in the respective matrices. Take the product $E$ of the two spectral projectors for $\xi_i,\xi_j$. It fixes $v$ on the left. Differentiating $E^2=E$ shows $\mathop{\mathrm{tr}}((\delta E)X)=0$ for every $X$ commuting with $E$. Since $E(C_i-\xi_i I)$ is nilpotent, differentiation gives $\mathop{\mathrm{tr}}(E\delta C_i)=(\delta\xi_i)\mathop{\mathrm{tr}} E$. The trace of the nonzero idempotent is nonzero in characteristic zero. The trace identity for $E$ therefore implies
```math
\delta_i \xi_j-\delta_j \xi_i
=\overline{a_i}\xi_j-\overline{a_j}\xi_i .
```

Pairing $v$ with the empty-word columns gives a nonzero symmetric array $y$, since otherwise $v$ would kill all the columns, including the axes. Apply $Y$ to the adjoint rows. Multiplication by $t$ and reduction give the first-order equations at $\xi$. For the combinations with $c$ in Step 2 the first-order terms cancel exactly, so reduce those combinations **without** multiplying by $t$. Thus $y$ kills every row used in the normal minors for every multiple of $\xi$.

The prime ideal of this ray is involutive by the displayed Frobenius identity. Its base is $J\subseteq P$. This is precisely the ray excluded by Step 2. Thus [`no_bad_prime`](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/FrameSymbol.lean) proves the triangular test at every prime above $I$. Step 1 gives `Gromov.Curved.case42` in all positive dimensions. At dimension zero there are no tensor components and `Gromov.Curved.zero_source` uses $V=0$. Applying [`case42_nonlinear`](../../../partial/gromov-42-smooth-targets/PROOF.md) gives the nonlinear assertion.
