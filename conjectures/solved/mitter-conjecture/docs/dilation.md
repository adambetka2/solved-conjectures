# Dilation and the Mitter conjecture

This is a proof outline for [the two Lean theorems](../PROOF.md). We write
$L$ for the operator in [equation (3) of Jiao, Kang and Shi](https://bimsa.net/doc/publication/15097.pdf#page=4),
$E$ for the generated Lie algebra and $g$ also for multiplication by $g$.
Throughout, $E$ has finite real dimension. The earlier
[proposed obstruction](quadratic_obstruction.md) suggested using a radial
projection and positive weights. We give the steps used in Lean, including
the passage from observations to arbitrary multipliers.

## From a nonlinear multiplier to a projection

The [differential operator representation](../lean/WeakMitter/DifferentialAlgebra.lean)
is unique. There is a common bound for the orders of the operators in $E$,
by taking a finite spanning set. For multipliers in $E$ we have

$$
[[L,g],k]=\nabla g\cdot\nabla k .
$$

[Ocone's degree bound](../lean/WeakMitter/Polynomiality.lean#L855),
stated as [Theorem 2.11 of the survey](https://bimsa.net/doc/publication/15097.pdf#page=7),
gives a polynomial of degree at most two for each such $g$. Briefly, the
principal symbol of $(\mathop{\mathrm{ad}}L)^d g$ at order $d$ is
$(p\cdot\nabla_x)^d g$. It vanishes for $d$ above the order bound.
Taylor's formula along lines gives a common degree bound. A polynomial
of degree $d>2$ would give one of degree $2d-2>d$ by taking the square
of its gradient. Iteration is impossible.

In [orthonormal coordinates](../lean/WeakMitter/Axes.lean) write
$g=\sum_i(d_i x_i^2/2+b_i x_i)+c$. We can form $\sum_i(d_i x_i+b_i)^2$.
On a sum of the same squares with coefficients $w(d_i)$ the operator
$[[L,g],\cdot]$ multiplies the coefficients by $2d_i$. For a nonzero
eigenvalue $\lambda$, [polynomial interpolation](../lean/WeakMitter/Eigenmodes.lean)
therefore gives

$$
q=\tfrac12\sum_{d_i=\lambda}(x_i+b_i/\lambda)^2\in E .
$$

Only linear combinations and gradient pairings of functions are needed
here. This observation will let us work inside the subspace of multipliers
independent of a given set of coordinates. By an orthogonal change and
a translation we can take $q=|y|^2/2$, with $y$ in a nonempty coordinate
block and $z$ in its complement. The [change of variables](../lean/WeakMitter/Coordinates.lean)
preserves the form of the operator and finite dimensionality, and affine
functions stay affine.

## Dilation and the order filtration

Set $e=q$, $H=[L,e]$, $Y=[H,L]/2$, $N=\mathop{\mathrm{ad}}e$ and
$D=\mathop{\mathrm{ad}}H$. Then $[H,e]=2e$ and $[e,Y]=H$. The order-one
symbol of $H$ is $y\cdot\xi$, where $(\xi,\eta)$ are dual to $(y,z)$.
The order-two symbol of $Y$ is $-|\xi|^2/2$. Consequently $(D+2)Y$
has order at most one and is killed by $N$.

To [complete the triple](../lean/WeakMitter/Triple.lean), put
$V_k=\ker N\cap\mathop{\mathrm{im}} N^k$. For $v=N^ku$ in $V_k$,
the bracket relations give

$$
(k+1)(D-k)v=N^{k+1}[Y,u].
$$

In particular $(D-k)V_k\subset V_{k+1}$. These spaces eventually vanish,
as the kernels of the powers of $N$ stabilize. Thus on $\ker N$ any
eigenvalue of $D$ is a nonnegative integer. The subspace of $\ker N$
of order at most one is $D$-stable. On it $D+2$ is injective and hence
surjective. Subtract from $Y$ the preimage of $(D+2)Y$ in this subspace.
The [resulting operator](../lean/WeakMitter/Dilation.lean#L38) $F$
satisfies

$$
[e,F]=H,\qquad [H,F]=-2F,\qquad \sigma_2(F)=-|\xi|^2/2.
$$

Call $P$ highest of weight $w$ if $[e,P]=0$ and $DP=wP$.
Suppose $P$ has positive order $d$ and $w\ne0$. Let $A$ be its principal
symbol and put $G=\xi\cdot\partial_y A$. With
$`\{P,Q\}=P_p\cdot Q_x-P_x\cdot Q_p`$ for $p=(\xi,\eta)$, the symbol
identities from $[e,P]=0$ and $[e,[F,P]]=wP$ are

$$
 y\cdot\partial_\xi A=0,\qquad
 y\cdot\partial_\xi G=wA .
$$

The symbol of $[[F,P],P]$ at order $2d$ is $`-\{G,A\}`$. To show it
cannot vanish, let $\ell$ be the lowest degree in $\xi$ in $A$. Put
$A_t(x,\xi,\eta)=t^{-\ell}A(x,t\xi,\eta)$ and
$G_t=\xi\cdot\partial_y A_t$. Both extend across zero by
[polynomiality in the momenta](../lean/WeakMitter/Scaling.lean), with
$A_0\ne0$. The two symbol identities persist for $A_t,G_t$.
If $`\{G,A\}=0`$, rescaling gives

$$
 \{G_t,A_t\}_{y,\xi}+t\{G_t,A_t\}_{z,\eta}=0 .
$$

Hence $`\{G_0,A_0\}_{y,\xi}=0`$. If $G_0$ were nonzero,
$G_0^2(r-|x|^2-|p|^2)$ would have a positive interior maximum for
sufficiently large $r$. There its bracket with $A_0$ in $(y,\xi)$ must
vanish. By the product rule and $`y\cdot\partial_\xi A_0=0`$ the bracket
is $-2G_0^3$, a contradiction. Thus $G_0=0$ and $wA_0=0$, also impossible.

For integral $w\ge2$ the new operator is highest of weight $2w-2$.
Iteration [doubles the order](../lean/WeakMitter/HighestOrder.lean)
each time, contradicting the common bound. Hence all such highest
operators are multipliers. On these, $D$ acts as the Euler operator
$\mathcal R=y\cdot\nabla_y$. The degree bound excludes highest weights
above two. In particular $V_k=0$ for $k\ge3$, by descending induction
from a vanishing $V_k$ using $(D-k)V_k\subset V_{k+1}$.
On $\ker N$ we now have $D(D-1)(D-2)=0$.

Since $L+F\in\ker N$, [split it](../lean/WeakMitter/Splitting.lean) as

$$
 L+F=C+B+Q
$$

with weights $0,1,2$ respectively. Here $Q$ is multiplication, $B$ has
order at most one because $D(L+F)$ does, and $C$ has principal part
$\Delta_z/2$. Also $[C,F]=0$, since this bracket is killed by $N$
and has weight $-2$.

## Excluding nonlinear observations

The observation square in $L$ matters here. Suppose $h_j$ is nonlinear.
Use one of its nonzero Hessian eigenvalues to obtain the projection above.
In the translated coordinates

$$
h_j(y,z)=\lambda |y|^2/2+h_j(0,z),\qquad \lambda\ne0 .
$$

Write $r=\dim y$, $s=\dim z$. Define a [positive function](../lean/WeakMitter/Gauge.lean)
by

$$
u(y,z)=\int_0^1 y\cdot f_y(ty,z)\,dt,\qquad p=e^u.
$$

Here $f_y$ is the $y$ component of the drift. Differentiating along
rays gives $\mathcal R u=y\cdot f_y$. Since
$H=\mathcal R+r/2-y\cdot f_y$, we have $Hp=(r/2)p$. For any operator $P$
define the following [linear maps](../lean/WeakMitter/Evaluation.lean)
to smooth functions, where $x=(y,z)$ and $x_i$ also denotes multiplication.

$$
 c(P)=Pp/p,\quad v_i(P)=[P,x_i]p/p,\quad
 \delta(P)=c(P)-\sum_i\partial_i v_i(P),\quad
 o(P)=z\cdot v_z(P).
$$

If $DP=wP$, the eigenfunction identity gives $\mathcal R c(P)=w c(P)$.
Commuting with $x_i$ adds one to the weight for a $y$ coordinate and
zero for a $z$ coordinate. Differentiation in that coordinate subtracts
the same quantity. It follows that $\delta(P)$ and $o(P)$ have Euler
weight $w$. Also $o(Q)=0$ since $Q$ is multiplication.

For $R\ge1$ consider the region
$R^2\le |y|^2\le3R^2$, $|z|\le1$. An Euler eigenfunction $g$ of weight
$w\le d$ grows there at most as $R^d$. Indeed
$(g(ty,z)/t^d)^2$ is nonincreasing for $t\ge1$ and the region at
$R=1$ is compact. Applying this to $L=C+B+Q-F$ proves the
[bounds](../lean/WeakMitter/Growth.lean#L137)

$$
 |\delta(L)|\le A R^2,\qquad |o(L)|\le B_0 R
$$

for fixed nonnegative $A,B_0$. With $b=v(L)=\nabla u-f$ we have
$y\cdot b_y=0$. Expanding the derivatives gives the
[identity](../lean/WeakMitter/Adjoint.lean#L85)

$$
 \mathcal A p=0,\qquad
 \mathcal A=\tfrac12\Delta-b\cdot\nabla+
 \delta(L)+\tfrac12\sum_j h_j^2 .
$$

On this region put $t=|y|^2/R^2$, $a=1-(t-2)^2$, $c=1-|z|^2$ and
$\phi=a^2c^2$. The positive maximum of $\phi/p$ is attained in the
interior, since $\phi$ vanishes on the boundary and is positive at
$|y|^2=2R^2$, $z=0$. At a maximum with value $\gamma$, the function
$\phi-\gamma p$ has zero value and gradient and nonpositive Laplacian.
Thus $\mathcal A\phi\le0$ by the [comparison argument](../lean/WeakMitter/Comparison.lean).

To bound the cost of the cutoff write
$J(v)=|\nabla v|^2+v(\Delta v-2b\cdot\nabla v)$. The gradients of $a,c$
are orthogonal. Their contributions to
$(\tfrac12\Delta-b\cdot\nabla)\phi$ are $c^2 J(a)+a^2 J(c)$.
For $a$ we have $b\cdot\nabla a=0$,
$|\nabla a|^2=16(t-2)^2t/R^2\ge(1-a)/R^2$ and
$\Delta a\ge-(24+4r)/R^2$. For $c$ we have
$|\nabla c|^2\ge1-c$ and $\Delta c-2b\cdot\nabla c\ge-2s-4B_0 R$.
Using $1-Dv\ge-D^2v^2$ gives the [two lower bounds](../lean/WeakMitter/Boundary.lean)

$$
 J(a)\ge-(25+4r)^2 R^2 a^2,\qquad
 J(c)\ge-(1+2s+4B_0)^2 R^2 c^2 .
$$

Dividing by $\phi>0$ at the contact point proves that
$\sum_j h_j^2\le K^2R^2$ there for one constant $K$ independent of $R$.
But $|h_j(y,z)|\ge|\lambda|R^2/2-\sup_{|z|\le1}|h_j(0,z)|$ throughout
the region. This is impossible for large $R$. This proves
[the observation assertion](../lean/WeakMitter/Observation.lean#L120)
without a growth hypothesis on $f$.

## Arbitrary multipliers and maximal projection rank

We now only use that the observations are affine. A general multiplier
$g$ in $E$ need not appear in the potential $\sum h_j^2$, so the previous
comparison does not directly apply to it.

If some such $g$ is nonlinear, at least one model of the given dimensions
with finite algebra and affine observations has a nonzero projection
$q=|y|^2/2$. Choose a model and block of [maximal dimension](../lean/WeakMitter/Rank.lean)
among these. Orthogonal changes and translations keep us within the same
class. Any multiplier $k$ with $|\nabla k|^2=2k$ is a translated projection
of this form, possibly zero. Indeed diagonalization and coefficient
comparison give eigenvalues in $`\{0,1\}`$, zero linear terms along the
kernel and the required constant term. Its Laplacian is its rank.

A multiplier independent of $y$ must be affine. Otherwise the projection
construction inside that subspace gives a nonzero projection $k$ independent
of $y$. Then $|\nabla(q+k)|^2=2(q+k)$ and $\Delta(q+k)>\Delta q$,
contradicting maximality. For every multiplier $g$ the restriction
$g(0,z)$, extended constantly in $y$, is also a multiplier, since it is
$(1-\tfrac32\mathcal R+\tfrac12\mathcal R^2)g$. If $\mathcal R g=g$,
the degree bound says $g=a(z)\cdot y$ with $a$ affine. Apply the restriction
to $|\nabla g|^2$. It says $|a(z)|^2$ is affine, so $a$ is constant by
the midpoint identity. Thus [weight-one multipliers](../lean/WeakMitter/MixedTerms.lean)
are linear functions of $y$ alone. The highest operators of weight two
are homogeneous quadratics in $y$ alone. Denote this latter space by $J$.

## The critical point identity

Let $P$ be any finite-order differential operator and $k$ a quadratic
polynomial. If $[P,k]$ is multiplication by $r$, then
$r(x_0)=0$ wherever $\nabla k(x_0)=0$. This fact is useful because a
highest operator of weight one could still have order greater than one.

For $P=\sum_\alpha b_\alpha\partial^\alpha$ use the
[linear functional](../lean/WeakMitter/Weyl.lean#L96)

$$
 \tau(P)=\sum_\alpha(-1/2)^{|\alpha|}\partial^\alpha b_\alpha(x_0).
$$

It takes multipliers to their values at $x_0$. Write $`\{A,B\}_+=AB+BA`$
and $D_i=\partial_i$. On a monomial the product rule gives
$`\tau(\{D_i,P\}_+)=0`$. Moreover any additive functional vanishing on
multipliers and on all $`\{D_i,P\}_+`$ vanishes on all differential
operators. Indeed $`\{D_i,b\partial^\alpha\}_+`$ differs from
$2b\partial^{\alpha+e_i}$ by a term of lower order.

For affine $\ell$ vanishing at $x_0$, the functional
$`P\mapsto\tau(\{P,\ell\}_+)`$ has these properties. In commuting the two
anticommutators the error is $[P,[D_i,\ell]]=0$. Now use

$$
 [\{D_i,P\}_+,k]=\{D_i,[P,k]\}_++\{P,[D_i,k]\}_+ .
$$

Since $[D_i,k]$ is affine and vanishes at $x_0$, the same induction
shows $\tau([P,k])=0$. This proves the
[critical point identity](../lean/WeakMitter/Critical.lean#L142).

## Linear multipliers and the radical

Let $X=a\cdot y\in E$ and let $P$ be highest of weight one. Then
$r=[X,P]\in J$ and $[P,J]=0$, since the latter brackets are highest of
weight three. If the Hessian of $r$ has a nonzero eigenvalue $\mu$ with
orthogonal projection $V$, the projection calculation gives
$q_V=|Vy|^2/2\in J$. For every real $t$,

$$
 [P,q+tq_V-X]=r .
$$

Thus $r(y)=0$ whenever $y+tVy=a$. At $t=0,1$ this gives
$r(a)=r(a-Va/2)=0$. The difference of these two values is
$3\mu|Va|^2/8$, so $Va=0$. At $t=-1$ we may take $y=a\pm u$ for
any unit eigenvector $u$ in the image of $V$. Then
$r(a+u)+r(a-u)-2r(a)=\mu$, a contradiction.
[Consequently $`[X,P]=0`$](../lean/WeakMitter/LinearRadical.lean).

Let $I$ be the solvable radical of $E$. We show $X\in I$ by proving
that $X$ is in the kernel of the Killing form $\kappa$. Repeated
bracketing by $e$ lowers differential order, so $N$ is nilpotent.
Since $V_k=0$ for $k\ge3$, we get $N^3=0$. For any $Z$ put $U=N^2 Z$.
It is highest of weight two. Then
$NZ-\tfrac12[F,U]\in V_1$, using $N[F,U]=2U$ and
$N[F,[F,U]]=2[F,U]$. The [weight decomposition](../lean/WeakMitter/LinearWeights.lean)
gives

$$
 NZ=P_1+P_2+\tfrac12[F,U]
$$

with $P_i$ highest of weight $i$. Put $d=[F,X]$. Then $Nd=X$ and
$Dd=-d$. By invariance, $\kappa(d,P_1)=\kappa(F,[X,P_1])=0$.
The other two summands have weights two and zero and pair trivially
with $d$. Hence $\kappa(X,Z)=-\kappa(d,NZ)=0$ for all $Z$.
Cartan's criterion puts the kernel in $I$, which gives
[the required inclusion](../lean/WeakMitter/LinearRadical.lean#L119).

## An invariant space of first-order operators

Let $W$ be the highest operators of weight one and order at most one.
We show $[C,W]\subset W$. For $P\in W$ write the order-one symbol as
$A=p(y,z)\cdot\xi+b(y,z)\cdot\eta$. The condition $[e,P]=0$ gives
$y\cdot p=0$. Since $[[C,P],P]\in J$, its order-two symbol vanishes.
With $`G=\{|\eta|^2/2,A\}=\eta\cdot\partial_z A`$ this says $`\{G,A\}=0`$.
At $\eta=0$ this reads $|\nabla_z(p\cdot\xi)|^2=0$. Hence
$`G=\eta\cdot D_z b\,\eta`$. We need to prove $G=0$ without a growth
assumption on $b$.

Suppose $G\ne0$. Choose $K$ so $Y=K-|y|^2$ is positive at a witness and
put $Z=1-|z|^2/R^2$. Over $Y,Z\ge0$, $|(\xi,\eta)|=1$, let
$M$ be the maximum of $|G|YZ^4$. For large $R$ this is bounded below by
a fixed positive constant. By homogeneity and independence of $\xi$,
$|G|YZ^4\le M|\eta|^2$ for all momenta, with equality at the maximum.
Let $c$ be the signed value $GYZ^4$ there. The function
$cGYZ^4-c^2|\eta|^2$ has a local maximum of zero in all variables.
Taking its bracket with $A$ there and using $`\{G,A\}=0`$ and $y\cdot p=0$
gives the [identity](../lean/WeakMitter/PeakEquation.lean#L84)

$$
 M=4R^{-2}|z\cdot b(y,z)|\,Y Z^3 .
$$

At that point put $a=|z|^2/R^2$. Along the ray $t\mapsto tz$ the
derivative of $z\cdot b(y,tz)$ is $G(y,tz,0,z)$. Thus

$$
 Y Z^3 |z\cdot (b(y,z)-b(y,0))| \le M|z|^2 F(a),
 \qquad F(a)=1-35a/24+5a^2/8 .
$$

Indeed $t F(at^2)/(1-at^2)^3$ has derivative
$(1+\tfrac58at^2(1-at^2)^2)/(1-at^2)^4\ge(1-at^2)^{-4}$.
For $0\le a\le1$ one has [the bound](../lean/WeakMitter/RayBound.lean)
$4a F(a)\le7/8$. Consequently
$M\le 4K\sup_{Y\ge0}|b(y,0)|/R+7M/8$, impossible as $R$ increases.
This proves $G=0$ and thus [the invariance of $`W`$](../lean/WeakMitter/Transverse.lean#L136).

## Generation

Let $\mathcal B$ be the subalgebra of elements commuting modulo $I$
with $F,J,W$. Each observation is affine and splits into a projected
linear part and an affine transverse part, both in $E$ by applying $D$ and subtracting the result.
The first belongs to $I$. The second is highest of weight zero and
centralizes $F$ and $J$. Its bracket with $W$ is a weight-one multiplier,
hence lies in $I$. Thus all observations belong to $\mathcal B$.

By $[C,F]=0$, $[C,J]\subset J$ and $[C,W]\subset W$, Jacobi gives
$[C,\mathcal B]\subset\mathcal B$. Also $L-C=B+Q-F$ has bracket with
$\mathcal B$ in $I\subset\mathcal B$. Hence $[L,\mathcal B]\subset\mathcal B$.
The elements $Z$ satisfying both $[Z,\mathcal B]\subset\mathcal B$ and
$[Z,L]\in\mathcal B$ form a Lie subalgebra containing $L$ and the
observations. By [generation](../lean/WeakMitter/Generation.lean) it is
all of $E$. In particular $H=[L,e]\in\mathcal B$. Since $e\in J$,
this gives $2e=[H,e]\in I$. But the same relation puts $e$ in
[every derived ideal of $`I`$](../lean/WeakMitter/Radical.lean), contradicting
solvability and $e\ne0$.

This [rules out](../lean/WeakMitter/Reduction.lean#L82) a nonlinear
multiplier in any finite-dimensional model with affine observations.
Together with the observation assertion this proves
[the strong statement](../lean/WeakMitter/AffineMultipliers.lean#L18).
