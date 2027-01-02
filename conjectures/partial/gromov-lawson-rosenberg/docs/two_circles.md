# Two circular cuts

[`FiniteGLR.Collar.Bipolar.separation`](../lean/FiniteGLR/ProjectedEnergy.lean) separates the antiperiodic and projected periodic tests **on the same pair of cuts**. This concerns an explicit planar functional. The reference for the coefficient and the projection is the supplied draft, pp. 1, 6–7 and 16. The two-center calculation is an extra test of the proposed use of characters.

## The statement

Remove two open disks of radius $r$ with centers at $\pm d$ in the flat complex plane. For a constant potential $p>0$ the expression in [bipolar variables](../lean/FiniteGLR/BipolarStatement.lean) represents
```math
 4\int |\nabla u|^2+p\int |u|^2-\frac{2}{r}\int_{\partial}|u|^2 .
```
The boundary integral is over both circles in arclength. The minus sign comes from the outward normal of the exterior.

There is one smooth complex function in the coordinate variables with the following properties. For every $p>0$ there is $\delta>0$ such that for every $0<d<\delta$ and every $0<r\le d/2$ it has positive volume mass and strictly negative energy. It changes sign after an angular turn at either circle. It vanishes near the coordinate point representing infinity and at all points of the exterior at distance at least one from the origin. Its physical expression depends on $r,d$.

For the very same parameters, **every** periodic $C^1$ field of positive volume mass with arclength mean zero on each circle has quotient at least $p$. [`projected_nonempty`](../lean/FiniteGLR/ProjectedEnergy.lean) gives such a field of positive mass. The precise [comparison statement](../lean/FiniteGLR/SeparationStatement.lean) uses matching values for periodic fields and matching values and angular first derivatives with opposite signs for the smooth test. It uses iterated integrals of the given expressions. The projected estimate controls the gradient and boundary contribution independently of any volume term.

## Coordinates

Let $r=d/\cosh T$, $a=d\tanh T$, $D=\cosh t-\cos\theta$ and $h=a/D$. Use the [bipolar formulas](https://sanweb.lib.msu.edu/crcmath/math/math/b/b233.htm) with a reflection in the real axis,
```math
 Z(t,\theta)=h(\sinh t-i\sin\theta),\qquad -T\le t\le T,\quad -\pi<\theta\le\pi .
```
Omit $(0,0)$. The [bijection proof](../lean/FiniteGLR/FocalRatio.lean) uses $(Z+a)/(Z-a)=e^{t+i\theta}$ and the principal logarithm. The [metric calculation](../lean/FiniteGLR/BipolarMetric.lean) gives $Z_\theta=iZ_t$, $|Z_t|=h$ and the circles $|Z(\pm T,\theta)\mp d|=r$. The derivative of the inward radial unit vector of a circle, along its parametrization, is $-Z_\theta/r$. In particular the Dirichlet integral has no factor of $h$, volume has factor $h^2$, and arclength has factor $h(T,\theta)$. The planar integral formulas themselves are the definitions used in Lean. No manifold-level change-of-variables theorem is invoked.

## Negative field

Take $b(t)=\cosh(t/2)$ and $u=b(t)e^{i\theta/2}v(t,\theta)$ with a real smooth cutoff $v$ equal to one outside the central square of half-width $1/2$ and zero near the origin. The [point capacity estimate](../lean/FiniteGLR/PointCapacity.lean) makes $\int|\nabla v|^2$ arbitrarily small, uniformly for $T\ge1$. It averages successively smaller bumps whose gradients have disjoint support. The [two-dimensional rescaling](../lean/FiniteGLR/BoxIntegral.lean) preserves each individual Dirichlet integral.

[Integration in $`t`$](../lean/FiniteGLR/HalfWave.lean) uses $b''=b/4$ and $4bb'=\sinh t$ to give
```math
 4\int (|u_t|^2+|u_\theta|^2)
 = 4\pi\sinh T +4\int b^2|\nabla v|^2 .
```
The last summand can be made less than $\pi$. The [boundary estimate](../lean/FiniteGLR/BoundaryFlux.lean) uses
```math
 \frac1{\cosh T-\cos\theta}\ \ge\
 \frac1{\cosh T}+\frac{\cos\theta}{\cosh^2T}.
```
Thus the magnitude of the negative boundary term is at least $4\pi\sinh T+4\pi\tanh T\ge4\pi\sinh T+2\pi$. On the support of $v$ one has $D\ge c(\cosh t+1)$ for some $c>0$. Hence the volume mass is $O(d^2)$ uniformly in $T$, by [integration of $`1/(\cosh t+1)`$](../lean/FiniteGLR/TrialSupport.lean). Taking $d$ small makes the potential contribution less than $\pi$. Finally $r\le d/2$ implies $\cosh T\ge2$ and $T\ge1$.

## Periodic comparison

At each end let $m$ denote the unweighted angular mean of the periodic field $w$. The physical mean condition is $\int h w=0$, so $\int h|w|^2\le\int h|w-m|^2$. If $\cosh T\ge2$, then
```math
 \frac{2h(T,\theta)}r\le\frac{2\sinh T}{\cosh T-1}\le4\tanh T .
```
These are the [weighted trace inequalities](../lean/FiniteGLR/WeightedTrace.lean). Apply the [zero-mean estimate](../lean/FiniteGLR/Cylinder.lean) to $w-m$ separately on each half-cylinder, free at $t=0$. Each half pays its entire boundary cost. Adding gives [`projection_bound`](../lean/FiniteGLR/ProjectedEnergy.lean). This proves the claimed separation for the explicit functional.

## Scope

A negative antiperiodic test by itself cannot imply a nonpositive projected periodic test by an argument valid in this model. The singular behavior in a two-cut exterior can be different from a single outer-zero collar. This result leaves open a method exploiting the topology of the specific surgery manifold. In particular no construction of its belts, no classification of its metrics, and no global sign in Corollary 10 is inferred.
