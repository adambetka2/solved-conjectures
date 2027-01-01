# Two curvature bounds

For §3.A the second index is the dimension of the target. For §2.A it is the number of circle factors. In particular $(2,4)$ compares maps in $\mathbb R^4$ with subtori in $\mathbb R^8$. Both statements are read from [Gromov, pp. 8 and 12](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=10).

## Approximation of zero on the square flat torus

Let $F$ be a smooth isometric immersion of $\mathbb R^2/(2\pi\mathbb Z)^2$ into a closed ball of radius $\delta$ in $\mathbb R^4$, centered at zero. At a farthest point put $r=|F|$. The first and second derivative tests on $|F|^2$ give a unit normal $-F/r$ and a lower bound $A\ge I$ for the scalar second fundamental form in that direction multiplied by $r$. Let $B$ be the other scalar form with the same scaling in an orthonormal normal basis. Flatness gives
```math
\det A+\det B=0.
```
If the curvature bound $K$ had $r^2K^2<2$, then for each unit vector $v$,
```math
A(v,v)^2+B(v,v)^2<2,\qquad |B(v,v)|<1.
```
The determinants of $I+B$ and $I-B$ are both positive. Adding gives $\det B>-1$, which contradicts $\det A\ge1$. Thus $\sqrt 2\le rK\le\delta K$. The proof uses the [flat Gauss identity](../lean/ControlledCurvature/FlatGauss.lean), [maximum test](../lean/ControlledCurvature/RadialMaximum.lean), [two quadratic forms](../lean/ControlledCurvature/ShapeForms.lean), [surface estimate](../lean/ControlledCurvature/SurfaceBound.lean) and [torus charts](../lean/ControlledCurvature/TorusBound.lean).

In the other direction, the product of $m$ circles of radius $1/k$ with integer winding $k$ is isometric for the square angular metric. Its radius is $\sqrt m/k$ and its curvature is bounded by $k$ since $\sum v_j^4\le(\sum v_j^2)^2$. Take $k=\lceil i\sqrt m\rceil$. The radius is at most $1/i$, and the curvature is at most $i\sqrt m+1$. [ProductCircles.lean](../lean/ControlledCurvature/ProductCircles.lean) proves this and concludes the equivalence at $m=2$, including the endpoint.

[ReciprocalRadii.lean](../lean/ControlledCurvature/ReciprocalRadii.lean) gives the general passage from reciprocal radii to all positive radii by $i=\lceil1/\delta\rceil$. The loss in $i\delta$ is bounded by $\delta$. Any additional pointwise requirement on the chosen maps is preserved. The converse follows by restriction.

## Attainment by a closed Clifford subtorus

Let $q$ denote the number of circles of radius $1/\sqrt q$. A closed invariant two-subtorus has a rational tangent plane. One can choose two integer period vectors spanning it over $\mathbb R$. Conversely, the two rows of a rank-two integer matrix give a torus homomorphism of rank two with compact image. A finite covering does not change the local metric or curvature. This standard identification is the link between the term “subtorus” and the [integer definition](../lean/ControlledCurvature/Coefficient.lean). [CircleJets.lean](../lean/ControlledCurvature/CircleJets.lean) and [CircleMetrics.lean](../lean/ControlledCurvature/CircleMetrics.lean) compute the metric, radius and acceleration of the actual maps. [CliffordModel.lean](../lean/ControlledCurvature/CliffordModel.lean) proves the equivalence for these models.

For a vector $z$ in the plane the squared curvature quotient is
```math
\frac{q\sum_i z_i^4}{(\sum_i z_i^2)^2}.
```
With $p,r$ an orthonormal basis, testing the axes and both diagonals and using $\sum_i(q(p_i^2+r_i^2)-2)^2\ge0$ gives a lower bound $3/2$ for the supremum. Equality forces $q(p_i^2+r_i^2)=2$ for each $i$ and $2q\sum_i r_i^4=3$. See [FourthMoments.lean](../lean/ControlledCurvature/FourthMoments.lean).

Take primitive orthogonal integer vectors $u,v$ in the rational plane, chosen so $v_\ell=0$ for one index $\ell$. Write $A=\sum u_i^2$, $B=\sum v_i^2$ and $L=u_\ell$. Applying equality to $u/\sqrt A,v/\sqrt B$ gives
```math
2A=qL^2,\qquad B u_i^2+A v_i^2=B L^2,\qquad 2q\sum_i v_i^4=3B^2.
```
Primitivity of $v$ gives $B\mid A$. Write $d=A/B$. Then $u_i^2+d v_i^2=L^2$. If $qe=4t$ with $t$ odd and $3t$ squarefree, elimination gives
```math
3tL^4=2e d^2\sum_i v_i^4 .
```
Thus $d\mid L^4$ and $d\mid u_i^4$ for each $i$. Primitivity of $u$ implies $d=1$. The last equation makes $L$ even. Reducing $u_i^2+v_i^2=L^2$ modulo four makes all $u_i$ even, a contradiction. See [PeriodBasis.lean](../lean/ControlledCurvature/PeriodBasis.lean), [IntegerRows.lean](../lean/ControlledCurvature/IntegerRows.lean) and [CliffordPlanes.lean](../lean/ControlledCurvature/CliffordPlanes.lean).

This applies to $q=4$ with $e=t=1$ and every prime $q>3$ with $e=4,t=q$. For $q=53$, the printed vanishing threshold is $48$. The literal closed-subtorus assertion at zero error therefore fails. This concerns exact attainment. It does not preclude an optimal real plane, a nonclosed immersed subgroup or closed subtori at every positive tolerance.

For four circles use rows $(a,0,b,b),(0,a,b,-b)$ with $a/b$ rational approaching $\sqrt2$ from above. [FourCircles.lean](../lean/ControlledCurvature/FourCircles.lean) constructs such rows for every $C>\sqrt{3/2}$. The closed invariant infimum is strictly below the sharp coefficient $\sqrt2$ in four-space. [Transfer.lean](../lean/ControlledCurvature/Transfer.lean) formalizes the distinction between an arbitrary achieved bound and a particular choice of the function $\Delta$. The printed conditions do not force $\Delta(2,4)=0$.
