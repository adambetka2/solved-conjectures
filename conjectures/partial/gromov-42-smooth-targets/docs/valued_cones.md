# Specializing a cone

The [locked conjecture](../../gromov-42-curved-targets/docs/smooth_targets.md) concerns all smooth metrics in [item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42). The [pole reduction](pole_order.md) requires control of derivatives in addition to the existence of a valuation. Here are two separate results in the namespace `Gromov.CurvedNonlinear.Characteristic.Simple`.

## A place with derivative bounds

In [MonotonePlace](../lean/Gromov/CurvedNonlinear/Tools/MonotonePlace.lean), let $A$ be a commutative rational algebra, $D_i$ a finite family of derivations, $Q$ a stable prime and $f$ outside $Q$. Let $P$ be minimal among stable primes containing $Q$ and $f$. Then `monotone_place` gives a point $p:A\to K$ with $K$ the fraction field of its image, a valuation ring $V$ centered at $P$ on the image and extensions $E_i$ of the derivations satisfying
```math
Q\subseteq\ker p,\qquad p(f)\ne0,\qquad |E_i x|\le |x|\quad(x\in K).
```
The kernel can be larger than $Q$. Commutation is unnecessary.

Start with a valuation centered at $P$ on an algebraic closure of the fraction field of $A/Q$. Choose $t_k$ with $|t_k|^{k+1}$ equal to the largest value of a derivative word of $f$ of length at most $k$, including the empty word. Measure elements by the largest weighted word value $|t_k|^{|w|}|D_w x|$, setting this measure to zero when every word is smaller than every power of $|t_k|$. A non-negligible maximum is attained in a finite set. Normalized elements with a unit word remain of that kind under products, because the differential core of the prime of zero residue in the integral word algebra is prime in characteristic zero. The resulting valuation loses at most one factor of $|t_k|$ per differentiation. Minimality at $P$ ensures that $f$ survives. In an ultrafilter limit, allow any fixed power of $|t_k|$ in a comparison. The derivative loss disappears, $f$ has value less than one, and minimality identifies the center. See [TaylorValuation](../lean/Gromov/CurvedNonlinear/Tools/TaylorValuation.lean), [DifferentialRadius](../lean/Gromov/CurvedNonlinear/Tools/DifferentialRadius.lean) and [LimitValuation](../lean/Gromov/CurvedNonlinear/Tools/LimitValuation.lean).

## Preserving the bracket

Let $p:R\to F$ have fraction field $F$, and suppose a valuation ring $V$ contains the image. Suppose the $D_i$ lift to $E_i$ with the bound above. For $L/F$ algebraically closed and $z\in L^m$ nonzero, assume the kernel of evaluation at $z$ over $F$ is invariant under scaling. Suppose the evaluation kernel over $R$ is closed under the bracket
```math
\{A,B\}=\sum_i(\partial_{z_i}A\,D_i B-\partial_{z_i}B\,D_i A).
```
Then [`specialize_cone`](../lean/Gromov/CurvedNonlinear/Tools/ContactLimit.lean) gives a field point of $R$ with kernel the center and a nonzero vector over this field. Their joint evaluation kernel still contains the original kernel and is closed under the bracket. No assertion of equality of these kernels is made.

First, the derivative bound passes to algebraic elements of an algebraically closed valued extension of residue characteristic zero. For a root $a$ of a separable polynomial choose a nearest point $b$ among zero and the roots of the derivative. The factorization of the derivative gives coefficient bounds on the ball of radius $|a-b|$. Integrating the coefficients preserves the bound with one additional factor of the radius. The root condition controls the constant. Expand around $b$, whose degree is smaller, and differentiate the equation to bound the derivative of $a-b$. See [RootRadius](../lean/Gromov/CurvedNonlinear/Tools/RootRadius.lean) and [AlgebraicBound](../lean/Gromov/CurvedNonlinear/Tools/AlgebraicBound.lean).

Choose independent linear coordinates $w=Cz$ with integral coefficients such that the $z_i$ are algebraic over $F(w)$ and integral in every extension in which the $w_j$ are integral. To eliminate a coordinate, take a primitive equation and choose a direction where its reduction is nonzero. A pole in that direction would recover the excluded direction after scaling. See [RadialParameter](../lean/Gromov/CurvedNonlinear/Tools/RadialParameter.lean). Extend the valuation by the Gauss valuation on the independent coordinates and then to $L$. Every $w_j$ is a unit. Both the horizontal derivatives $T_i$ fixing $w$ and the vertical derivatives $\delta_j$ with respect to $w_j$ satisfy the derivative bound on the algebraic elements over $F(w)$.

At the generic point, fiber gradients of the equations span the annihilator of the vertical tangent vectors $\delta_j z$. This follows by extending a derivation on the coordinate ring and using separability. The bracket condition says that the matrix $(T_i z_l)$ is symmetric when paired with vectors in this span. If $A$ vanishes after reduction, the entries $\delta_j A$ have zero residue. Its fiber gradient can therefore be replaced by
```math
\nabla_z A-\sum_j(\delta_j A) C_{j,*}.
```
This vector has the same residue and lies in the span. Pair two such lifts and use the chain rule with $T_i A$ of zero residue. This proves the bracket identity at the new point. See [VerticalSpan](../lean/Gromov/CurvedNonlinear/Tools/VerticalSpan.lean), [ContactForm](../lean/Gromov/CurvedNonlinear/Tools/ContactForm.lean) and [GradientLift](../lean/Gromov/CurvedNonlinear/Tools/GradientLift.lean).

## Application to metric induction

A prime moving in the horizontal directions has no lifts of all $D_i$ to its fraction field. Even in the stable case, one must account for the new kernel in the place construction and convert the adjoint solution to data that specialize. The [bracket argument](bracket_position.md) excludes moving primes. The [stationary frame](stationary_frame.md) keeps the kernel fixed and the [weighted frame](weighted_frame.md) supplies a characteristic ray after reduction. The build target is `lake build +Gromov.CurvedNonlinear`.
