# The subfreedom obstruction

The route was recorded on 28 December 2026 before formalizing it. The locked target is unchanged. See [the theorem statements](../PROOF.md).

Use [Gromov §3, pp. 11–12](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=13), including the requirement of $m$-subfreedom at $N=s_m+m$. Take exponential images for the given Riemannian metric on $X$. There is no assumption of orientability. The proof discards the conditions about poles and freeness on the images.

## A sign change

On $P=(x,y,z)\in\mathbb R^2\times\mathbb R^2\times\mathbb R$ put
```math
\eta=dz+y\cdot dx,\qquad g=dx^2+dy^2+\eta^2.
```
For integral translations $(a,b,c)$ set $\sigma=(-1)^{a_1}$. Identify
$(x,y,z)$ with $(x+a,\sigma y+b,\sigma z+c-b\cdot x)$.
The pullback of $\eta$ is $\sigma\eta$. The action preserves $g$. Reducing the $x$, $y$ and $z$ coordinates successively gives a compact fundamental set. A nonidentity transformation moves at least one coordinate by at least one. Open coordinate balls of radius $1/2$ inject into the quotient. [QuotientAtlas.lean](../lean/ControlledCurvature/QuotientAtlas.lean) translates the local exponential and rank conditions across these charts.

In a frame of four horizontal lifts and the central vector $Z$, a glide acts by the diagonal signs $(1,1,-1,-1,-1)$. Take the determinant $D$ of the first and symmetric second differentials of the lifted map using this frame at the point. In the second derivatives, evaluate the bilinear differential on the frame vectors. The coordinate changes are affine. There are three negative linear slots and $2\cdot3=6$ negative quadratic slots, hence a negative product. [JetDescent.lean](../lean/ControlledCurvature/JetDescent.lean) gives $D(\gamma P)=-D(P)$ for such a glide.

## The boundary argument

Replace freeness by $D\ne0$ in [the weakened recursion](../lean/ControlledCurvature/FreeLayers.lean), which is valid by [orientation_nonzero](../lean/ControlledCurvature/JetOrientation.lean). Local slices have points off them in every neighborhood. Descending in depth gives at least one nonzero value. By the glide there are both signs. The boundary $`B=\partial\overline{\{D>0\}}`$ is therefore nonempty by connectedness, and $D$ vanishes there.

Suppose $B$ has no patch contained in a regular level set and containing an exponential hypersurface centered at each of its nearby points. First prove inductively that no point in an open set of uniformly bounded recursion depth $k$ lies on $B$. Here a uniform depth means that the same integer $k$ is a witness throughout the open set.

At depth zero this follows from $D\ne0$. At positive depth, off the given slice the induction hypothesis applies. Straighten the slice in a small product neighborhood. Each open side is connected and misses $B$, hence is either inside or outside $`\overline{\{D>0\}}`$. The two sides at a boundary point have to be different. Both inside would give an interior point. Both outside would exclude positive values even on the slice, since positivity is open. It follows that the whole slice patch lies on $B$, and locally $B$ is contained in the slice. Applying the same argument at its neighbors with the same depth contradicts the supposition.

Finally, even if the depth depends on the center, each center has one finite depth. Off its slice the previous paragraph excludes $B$ at the lower depth. Apply the two-sides argument at every center once more. This gives the same contradiction. See [boundary_hypersurface](../lean/ControlledCurvature/SubfreeBoundary.lean).

## The local calculation

Let $\tau(U,V)=U_y\cdot V_x$, $\omega(U,V)=\tau(U,V)-\tau(V,U)$, $J(V)=(V_y,-V_x,0)$ and $L_P(V)=(V_x,V_y,-\tau(P,V))$. In affine coordinates the quadratic Christoffel term is

$$
\Gamma_P(V,V)=\eta_P(V)L_P(JV)+\tau(V,V)Z .
$$

[ContactMetric.lean](../lean/ControlledCurvature/ContactMetric.lean) computes it from the metric using the connection in the item 42 library. Along a geodesic $\eta(\dot P)$ is constant. A horizontal initial velocity $U$ therefore gives the time-one endpoint

$$
E_P(U)=P+U-\tfrac12\tau(U,U)Z .
$$

The [radial equation](../lean/ControlledCurvature/RadialGeodesics.lean) and [horizontal rays](../lean/ControlledCurvature/HorizontalRays.lean) give this conclusion directly for the parametrizations in the recursive definition.

On the patch let $d=0$ be a local equation with nonzero differential $\nu_P$. The exponential slice at $P$ has tangent space $\ker\nu_P$ by dimension. For horizontal tangent vectors $v,w$, the [strip](../lean/ControlledCurvature/RuledPatch.lean) $E_P(sw+tv)$ is in the patch near zero. At $Q=E_P(sw)$ its $t$-velocity $V$ satisfies

```math
\eta_Q(V)=\tfrac12 s\,\omega(w,v).
```

Its ordinary $t$-acceleration is $-\tau(v,v)Z$. Compare the second derivative of $d$ on this curve with that on the exponential ray at $Q$ having the same initial velocity. The Hessian terms cancel. By [ShiftedRays.lean](../lean/ControlledCurvature/ShiftedRays.lean) one obtains $`s\,\omega(w,v)\nu_Q(L_Q(Jv))=0`$. Thus if $\omega(w,v)\ne0$, letting $s$ tend to zero gives $\nu_P(L_P(Jv))=0$.

Write $(a,b,c,d_0)$ for the horizontal coefficients of $\nu_P$. The horizontal lifts of
```math
(c+b,d_0-a,-a-d_0,-b+c),\qquad (-d_0,c,-b,a)
```
give tangent vectors $v,w$. Both $\omega(w,v)$ and $\nu_P(L_P(Jv))$ equal $-(a^2+b^2+c^2+d_0^2)$. Hence all four coefficients vanish. The same holds at every nearby point. This is [vertical_normal](../lean/ControlledCurvature/HorizontalPlane.lean).

Now take the horizontal lifts of matching $x$ and $y$ basis vectors. They are tangent, and the skew form is nonzero. The displaced velocity at $Q$ is tangent but has nonzero $\eta_Q$ for small nonzero $s$. This contradicts $\ker \nu_Q=\ker\eta_Q$. See [no_contact_hypersurface](../lean/ControlledCurvature/ContactHypersurfaces.lean).
