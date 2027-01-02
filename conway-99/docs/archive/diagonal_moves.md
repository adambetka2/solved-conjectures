# Moving both endpoints

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and [the locked statement](../../lean/Conway99/TransportEnergy.lean) unchanged. On the [opposite diagonal space](square_correspondence.md) over the rationals, let $P$ denote the orthogonal projection. For every finite graph with Mathlib parameters $99,14,1,2$ consider $Z(X)=P(A(PX)A)$. Test the bounds
```math
 \|P(A d A)\|^2\le456,\qquad
 \dim(\mathrm{squareSpace})\le885
```
for each [square impulse](../../lean/Conway99/SquareImpulse.lean) $d$. This would lower the previous upper bound of [1120](triangle_energy.md) and leave a gap to the lower bound of 287.

[Zhang's cube inequality](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/conway-99/progress/2026-12-27-cube-prism/README.md) counts induced cubes in the whole graph. The present local count includes squares with common vertices. The aim is to bound the number of ordered squares moving each of four vertices to a neighbor, then estimate the multiplicity of the eigenvalue $-12$ for $Z$ after accounting for the vertex functions coming from the $-4$ eigenspace of $A$.

## Ordered moves

An impulse $d$ has value $1$ at $xy,yx$ and $-1$ at $uv,vu$ for a circuit $xuyv$. In [square_matches](../../lean/Conway99/SquareMatches.lean), count the circuits $aibj$ with $a\sim x,i\sim u,b\sim y,j\sim v$.

For $a\ne u,v$ there are at most $(2-A_{ua})(2-A_{va})-1$ choices of $i,j$, since $i=j=x$ is impossible. The other common neighbor of $i,j$ is forced. The sum of the upper bounds is 32. For $a=u$ we have $j=x$ or $j=y$. The first forces $b=v,i=y$. The second allows at most 12 choices of $i$ and each determines $b$. The same count holds for $a=v$, giving at most $32+2\cdot13=58$ moves.

For $a\sim x,b\sim y$ the entry $`2P(AdA)_{ab}`$ is at most the sum of three terms. The first is the indicator that $a,b$ are distinct nonneighbors. The second is $`A_{ya}A_{xb}`$ for $a\ne b$. The third counts moves with these $a,b$. The sums of the first two are $168$ and $2$ by $A^3=13A-12I+26J$ and the two common neighbors of $x,y$. So $`(AP(AdA)A)_{xy}\le114`$. Rotating the circuit and projecting gives $`(Z^2d)_{xy}\le114`$.

The [diagonal and second moment](../../lean/Conway99/DoubleMove.lean) satisfy
```math
 (Zd)_{xy}=-2,\quad
 \|Zd\|^2=4(Z^2d)_{xy}\le456,\quad
 \mathop{\mathrm{tr}}Z=-4158,\quad
 \mathop{\mathrm{tr}}Z^2\le237006.
```
For $X$ in the square space we have $AX+XA+X=0$, $XJ=0$ and hence $AXA=-12X$.

## Removing vertex directions

Let $B$ be the [potential map](../../lean/Conway99/VertexAction.lean), $\ell$ the row sum map and $F$ the projector onto the $-4$ adjacency eigenspace. Then $D=-BF\ell P/135$ projects onto the [44-dimensional space](../../lean/Conway99/NegativeLayer.lean) of $X=Bf$ with $Af=-4f$. On this space
```math
 \ell X=-135f,\quad 4\|\ell X\|^2=135\|X\|^2,\quad TX=9X,
 \qquad T=PLP,\qquad L(X)=AX+XA+X.
```
For $W=AX-XA$ we have $\ell W=-18\ell X$ and $JWJ=0$. Expanding the norm of $99W-WJ-JW$ gives $`99\|W\|^2\ge2\|\ell W\|^2`$. The [commutator estimate](../../lean/Conway99/SkewLoad.lean) now gives
```math
 \langle X,ZX\rangle=8\|X\|^2+2\|\ell X\|^2-\tfrac12\|W\|^2
 \le-\tfrac{769}{22}\|X\|^2,\qquad \mathop{\mathrm{tr}}(DZ)\le-1538 .
```
No invariance of the 44-dimensional space under $Z$ is needed.

## Rank comparison

The [adjusted operator](../../lean/Conway99/DoubleRank.lean) $R=Z+12P+42D$ kills the square space and factors through $P$. It has trace 22638 and second moment $\mathop{\mathrm{tr}}R^2\le429366$. On its range, $(R-19I)^2$ is positive semidefinite. Thus
```math
 430878\le38\mathop{\mathrm{tr}}R-\mathop{\mathrm{tr}}R^2
 \le361\mathop{\mathrm{rank}}R,\qquad m+\mathop{\mathrm{rank}}R\le2079 .
```

[Theorems `double_rank`, `double_upper`, `double_bounds` and `double_threshold`](../../lean/Conway99/DoubleRank.lean) give rank at least 1194, $287\le m\le885$ and $56\le\dim P_c\le654$ for every triangle ordering $c$. They also show that $m\le308$ would imply $b\le98$ and $m\le314$ would imply $b-\kappa\le99$. Neither hypothesis has been established.

Run `lake build +Conway99.DoubleRank` for the targeted build. The 16 statements from `square_matches` through `double_threshold` in the [audit](../../lean/Conway99/Audit.lean) passed blind statement review. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The joint export with the preceding 80 statements passed `leanchecker-paranoid --from-export`.
