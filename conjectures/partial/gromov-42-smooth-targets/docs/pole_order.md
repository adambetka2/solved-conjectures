# Derivative order of poles

The target is [Gromov 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42), with the [existing definitions](../../gromov-42-curved-targets/docs/smooth_targets.md). See the [literature review](involutivity_literature.md) and [dimension reduction](../PROOF.md). For $n>0$ and $q>s_n=n(n+1)/2$ this asks for a differential right inverse of the linearization of metric induction, depending differentially on the map on a strong Whitney open dense set, for arbitrary smooth target metrics of any signature. The earlier reduction left a range starting at $12\to79$. The [full proof](../../../solved/gromov-42-infinitesimal-inversion/PROOF.md) covers every dimension in the question.

**Partial result.** The [Taylor criterion](simple_systems.md) detects an obstruction at a smaller prime $Q$ than the prime $P$ relevant for genericity. Try to normalize the auxiliary data at $Q$ so they can be specialized to $P$. The theorem below bounds the derivative order at which every such normalization must fail at a bad $P$. It gives no estimate on the size of a pole.

## Statement

Let $R$ be the polynomial ring in map and connection jets, $D_i$ the horizontal derivatives, and $I$ the universal adjoint multiplier ideal. A test at $P$ consists of $n+1$ polynomials in $P$ with a triangular Jacobian in positive order map jets whose diagonal entries are outside $P$.

Take any prime $P$, any prime $Q\subseteq P$ minimal over $I$, and a characteristic zero field point $p:R\to K$ with kernel $Q$. A valuation ring $V\subseteq K$ is centered over $P$ if it contains $p(R)$ and its maximal ideal contracts to $P$. The two kinds of data use commuting derivations $T_i$ of $K$.

1. If $Q$ is not horizontally stable, take $K=\mathop{\mathrm{Frac}}(p(R))$. Take a normalized basis of the space spanned by $(p(D_i f))_i$ for $f\in Q$. Place each basis vector in the row of its pivot in a matrix $N$, with other rows zero and pivot columns equal to the corresponding unit vectors. All entries must lie in $V$. Require
   ```math
   T_i(p(f))=\sum_j (\delta_{ij}-N_{ji})p(D_j f).
   ```
2. The second kind requires $T_i p=pD_i$. Write $U_j=\partial_j X$, $H_{ij}=\partial_i\partial_j X+\Gamma(X)(U_i,U_j)$ evaluated at $p$. Take $a\ne0$, a covector $v$ and a symmetric array $y$, all with entries in $V$. Require some $y_s=1$, and $a=1$ or some $v_i=1$. The equations are
   ```math
   \sum_{i,j}\big(aH_{ij} y_{ij}+U_j(v_i y_{ij}+a T_i y_{ij})\big)=0,
   \qquad a(T_i v_j-T_j v_i)=(T_i a)v_j-(T_j a)v_i .
   ```

[`frames_exist` and `bounded_pole`](../lean/Gromov/CurvedNonlinear/Tools/PoleOrder.lean) give the following.

* There is a choice of field, point, valuation and data of one of these kinds for every such $Q,P$.
* There is one $b=b(n,q)$ such that if $P$ fails the test, **every** such choice has an entry of $N$ or $(a,v,y)$ with some derivative $T_{i_1}\cdots T_{i_d}$ outside $V$ for $1\le d\le b$.

[`chart_bound`](../lean/Gromov/CurvedNonlinear/Tools/PlaneBound.lean) gives more. One finite list of tests suffices in the absence of poles. It works for a commutative rational algebra, a subring containing the image of $R$, and any prime of that subring. For the plane case the hypotheses use a unit diagonal entry, vanishing of the symbol minors on the row space, the displayed rule and $T_i N_{kj}=T_j N_{ki}$. For the second case the scale must be a non-zero-divisor. Neither the subring nor the prime has to be closed under differentiation.

## Proof

The [integral basis](../lean/Gromov/CurvedNonlinear/Tools/IntegralPlane.lean) is obtained by pivot elimination over the valuation ring. The complementary directions kill the defining equations of $Q$. Their derivations lift to the fraction field. The commutator gives another tangent direction, supported only on the pivot coordinates, hence zero. This also gives symmetry of the derivatives of $N$. The symbol minors vanish by the conormal criterion. See [PlaneMotion](../lean/Gromov/CurvedNonlinear/Tools/PlaneMotion.lean).

For stable $Q$, [FormalSolution](../lean/Gromov/CurvedNonlinear/Tools/FormalSolution.lean) gives a nonzero adjoint solution $Y$ in a differential field. Divide by a component $f$ so $y=Y/f$ has integral coordinates, then normalize $(1,(T_i f/f)_i)$ to $(a,v)$. The product rule and commutation give the displayed equations. See [ValuedSolution](../lean/Gromov/CurvedNonlinear/Tools/ValuedSolution.lean).

First suppose all derivative words stay in the subring. Elements with this property form a differential subring containing the data and the image of $R$. Pull the prime back to it. Pass to the largest differential ideal it contains and then to a field. In the plane case [HorizontalCore](../lean/Gromov/CurvedNonlinear/Tools/HorizontalCore.lean) implements the motion by combining the original derivations and formal Taylor shifts on a tensor product. [NormalPlane](../lean/Gromov/CurvedNonlinear/Tools/NormalPlane.lean) uses symmetry to show that substitution of a generic linear combination of the rows has bracket-closed kernel. The characteristic exclusion then contradicts test failure.

In the other case a surviving $a$ lets one twist each $T_i$ by multiplication by $v_i/a$. The resulting commuting operators give a nonzero solution of all prolonged equations, contradicting full span. If $a$ vanishes, first cancel it in the normal equations and the alternating phase identity before passing to the field. The nonzero $v$ now gives an integrable characteristic direction, excluded by [Hyperplane](../lean/Gromov/CurvedNonlinear/Tools/Hyperplane.lean). See [ProjectiveSolution](../lean/Gromov/CurvedNonlinear/Tools/ProjectiveSolution.lean) and [SpecializationTest](../lean/Gromov/CurvedNonlinear/Tools/SpecializationTest.lean).

For a fixed choice of pivots, take a hypothetical family of exceptions indexed by the derivative cutoff and the finite set of tests. Use an ultrafilter extending the tail filter. In the product of the algebras take the subring of elements belonging to the designated subrings on a set in the ultrafilter, and similarly the prime. Every fixed derivative word now lies in the subring. A test at the resulting prime holds on a set in the ultrafilter, contradicting avoidance of the finite lists. There are finitely many pivots. See [LimitRing](../lean/Gromov/CurvedNonlinear/Tools/LimitRing.lean) and [PlaneBound](../lean/Gromov/CurvedNonlinear/Tools/PlaneBound.lean).

## Limits of the pole reduction

[`pole_failure`](../lean/Gromov/CurvedNonlinear/Tools/PoleOrder.lean) selects a tangential prime minimal among primes containing $I$ and failing the test if the geometric conclusion fails. All minimal primes $Q$ over $I$ below it are strictly smaller and impose conditions on arbitrarily high map jets. For every separating $b$, [`pole_reduction`](../lean/Gromov/CurvedNonlinear/Tools/PoleOrder.lean) would require one choice with **all** entries integral through order $b$ for one $Q$ at each such minimal bad prime in the remaining dimensions. In view of the pole theorem this condition would itself exclude those primes. Centering the valuation alone gives order zero. The [stationary frame](stationary_frame.md) and [weighted basis](weighted_frame.md) give a separate contradiction by extracting a nonzero characteristic direction.

The namespace is `Gromov.CurvedNonlinear.Characteristic.Simple`. Build with `lake build +Gromov.CurvedNonlinear`.
