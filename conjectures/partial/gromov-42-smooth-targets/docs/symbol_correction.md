# Symbol corrections in Gromov 42

## Target and status

[Gromov, item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks for generic infinitesimal invertibility of $`X\mapsto X^*h`$. The [locked statement](../../gromov-42-curved-targets/docs/smooth_targets.md) is [`Gromov.Curved.Conjecture42`](../../gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean). For $n>0$ and $q>s_n=n(n+1)/2$, it requires a differential right inverse for the linearization on a strong Whitney open dense set of maps, for every allowed source, target and smooth target metric of any signature. The two jet orders must work throughout that set. A proof would extend the [local openness and lifting results](../PROOF.md) to all these dimensions and metrics.

This is a partial result. Put $r=q-s_n$. The outstanding range is $3(r+3)\le n$, starting at $12\to79$. The two alternatives below are necessary consequences of failure. Neither one has been excluded, and constructing an algebraic obstruction alone would not disprove the geometric statement.

## What failure at 12 → 79 would require

[`uniform_twelve`](../lean/Gromov/CurvedNonlinear/Remaining/UniformCorrection.lean) gives two possibilities.

1. **Stationary.** Uniform loss as defined below occurs at the prime $P_0$ setting the connection jets to zero. There is also a stationary witness of nullity two. The statement does not identify its kernel with $P_0$.
2. **Moving.** The correction map at $P_0$ vanishes. There is one prime $P$ with uniform loss, a nonzero horizontal tangent and the nilpotent described below. For **every** minimal prime $Q$ over the multiplier ideal $I$ with $Q\subseteq P$, the nullity jumps from $1$ to $2$, $1$ to $3$, or $2$ to $3$. The starting nullity is measured at the generic point of the conormal cone of $Q$. The larger nullity occurs at a nonzero covector over $P$. The fields, covectors and jump sizes may depend on $Q$.

[`components` and `general_reduction`](../lean/Gromov/CurvedNonlinear/Remaining/ComponentJump.lean) give the general inequality $0< j< k$, $k(r+k)\le n$ for these jumps $j\to k$. Once the stationary case is excluded, it suffices to find one such $Q$ per moving $P$ on which no admissible jump is possible.

## The correction map

Write $R$ for the polynomial ring in map and connection jets, $D_i$ for the horizontal derivations, $A=R[\xi_1,\ldots,\xi_n]$ and $V=A^{s_n}$. The [multiplier ideal](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalSystem.lean) $I$ consists of scalars taking every value row into the module of prolonged formal adjoint equations. Write $L\subseteq V$ for the leading relations and $\mathfrak a=\mathop{\mathrm{Ann}}\nolimits_A(V/L)$.

For an adjacent pair $(u,v)$ of degrees $(k+1,k)$, the two entries are the highest two homogeneous layers of an [equation](../../gromov-42-curved-targets/lean/Gromov/Curved/GradedSlice.lean) of order at most $k+1$. The formal definition `Graded.Pair` allows sums of such pairs degree by degree. If two choices have the same $u$, their lower entries differ by an element of $L$.

Let $P$ be a prime of $R$ failing [`Tests`](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalBudget.lean). This means there are no $n+1$ equations in $P$ with triangular Jacobian and nonzero diagonal modulo $P$ in positive-order map jets. Let $C_P$ consist of elements whose every iterated horizontal derivative lies in $P$, including the derivative of order zero. Saturation at $P$ allows multiplication by a scalar in $R\setminus P$. The $R$-linear [`obstructionMap`](../lean/Gromov/CurvedNonlinear/Remaining/CorrectionMap.lean) is

$$
L\cap PV \longrightarrow V/\mathop{\mathrm{sat}}\nolimits_P(L+C_P V),\qquad u\longmapsto[v].
$$

For $n>0,\ q>s_n$, `map_criterion` gives $I\subseteq P$ if and only if this map is nonzero. Its specialization at $P_0$ is `flatMap`.

## One pair for all directions

A direction over $P$ is a prime $J$ of $A$ containing $\mathfrak a$, contracting to $P$, with at least one $\xi_i\notin J$. A correction $v$ is visible there if no $a\in A\setminus J$ satisfies $av\in L+C_PV$.

[`uniform_criterion`](../lean/Gromov/CurvedNonlinear/Remaining/UniformCorrection.lean) gives an equivalent form of $I\subseteq P$ under the same hypotheses. There is a threshold $d$ such that for every $k\ge d$ there is an adjacent pair $(u,v)$ of degrees $(k+1,k)$ with

- $u\ne0$ and all its coefficients in $P$,
- $[v]\ne0$ in the target of `obstructionMap`,
- $v$ visible at **every** direction over $P$.

The threshold may depend on $P$ and the pair may depend on $k$. The separate condition $[v]\ne0$ prevents vacuity when the set of directions is empty.

### Why the quantifiers hold

1. [`conormal_support`](../lean/Gromov/CurvedNonlinear/Remaining/ConormalSupport.lean) puts $\mathfrak a$ inside every minimal component's conormal ideal. At a minimal prime use the least power of a defining equation killing the value rows locally. Repeated differentiation leaves the normal monomial times an invertible rising factorial. The theorem `supported` produces a nonzero characteristic covector over $P$ when $I\subseteq P$.
2. [`taylor_top` and `escape_orders`](../lean/Gromov/CurvedNonlinear/Remaining/TaylorEquations.lean) show that the full equations span after horizontal Taylor expansion. Before expansion any row can be cleared locally up to terms in $P^m$ supported above an arbitrary order $b$. The denominator and the orders of the equations may depend on the row, $m$ and $b$. This gives no finite right inverse. Expanding only the leading relations retains [characteristic support](../lean/Gromov/CurvedNonlinear/Remaining/SymbolDescent.lean).
3. [`vertical_support`](../lean/Gromov/CurvedNonlinear/Remaining/DefectSupport.lean) localizes the failure of exactness. Suppose $f$ kills every lower class of a Taylor combination with zero upper entry. Multiplying the lower entries by $f$ and adjoining the leading relations vertically gives an exact first-order deformation for the bracket $`f\{-,-\}`$. At a minimal prime avoiding $f$ the factor cancels. The Noetherian Gabber argument and [`supported_zero`](../lean/Gromov/CurvedNonlinear/Remaining/TaylorSupport.lean) force every $\xi_i$ into that prime. Thus at a nonzero characteristic direction some lower class survives localization.
4. [Finite pivot elimination](../lean/Gromov/CurvedNonlinear/Remaining/PivotReduction.lean) removes upper coefficients outside $P$ one at a time. Taking [homogeneous components](../lean/Gromov/CurvedNonlinear/Remaining/PolynomialLoss.lean) gives an original polynomial pair with visible correction.
5. For $\xi_i\notin J$, prolongation sends $(u,v)$ to $(\xi_i u,\xi_i v+D_i u)$. If visibility is lost, the derivative term survives and its subsequent multiples have nonzero integer factors. [`one_exception`](../lean/Gromov/CurvedNonlinear/Remaining/CorrectionOrders.lean) allows at most one missing degree above a visible degree for fixed $P,J$.
6. Over $\mathop{\mathrm{Frac}}(R/P)$ the symbol polynomial ring is Noetherian. Finitely many primes suffice because every direction contains one of them. At a fixed sufficiently high degree combine the pairs using rational scalars. Each prime forbids at most one scalar at a time. This gives simultaneous visibility even if there are infinitely many directions.

## The moving prime

[`minimal_failure`](../lean/Gromov/CurvedNonlinear/Remaining/MinimalFailure.lean) takes $P$ minimal among primes containing $I$ and failing `Tests`. This differs from minimality over $I$. The Taylor extensions of $I$ and $P$ have equal radicals. If $P$ is horizontally unstable, [`normal_loss` and `normal_nilpotent`](../lean/Gromov/CurvedNonlinear/Remaining/NormalNilpotent.lean) give one $f\in P$ over the fraction field of $R/P$. Its horizontal gradient is nonzero and some $F\in\mathfrak a$ evaluates nontrivially on it. For the Taylor map $T$,

$$
\exists m\ge2,\quad T(f)^m\in (T(I)),\qquad
T(f)\notin (T(Q))\quad\text{for every minimal }Q\subseteq P\text{ over }I.
$$

In fact no element of $(T(Q))$ has that horizontal linear part. The gradient here is noncharacteristic, so it cannot be the covector witnessing a nullity jump.

## Open steps

- At $P_0$, it would suffice to lift every dropped leading relation into $P_0L$ after clearing a denominator outside $P_0$ by `stationary_nonflat`. Taylor solvability alone does not give this lift.
- For a moving prime, `uniform_reduction` gives another sufficient condition. At arbitrarily high degrees show that every adjacent pair with upper coefficients in $P$ has a lower term killed in some direction, which may depend on the pair. This would contradict `uniform_orders` and thus exclude that prime. A possible approach is to exploit the missing linear part above on one underlying component. Equality of radicals alone cannot supply it.

All new results are in `Gromov.CurvedNonlinear.Characteristic`. Build from the repository root with `lake build +Gromov.CurvedNonlinear`.
