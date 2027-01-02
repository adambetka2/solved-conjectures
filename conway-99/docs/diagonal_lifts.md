# Choosing diagonals and lifting the equations

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean), covering every graph with Mathlib parameters $99,14,1,2$ including graphs without symmetries. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. For $m$ the rational dimension of `squareSpace` seek $450\le m\le550$. A strict crossing would contradict existence. See the [literature record](literature_status.md#before-starting-work).

Use the [exterior test](boundary_turns.md#reading-only-exterior-squares) at a triangle $H$. It gives $s$ active squares, $E$ exterior squares, and $r$ ordered adjacent pairs among the fringe neighbors summed over exterior points. On every inactive square select either diagonal. The choices need not be consistent between squares. Take a pair $X,Y$ from the rational square space and its [commuting dual](archive/balanced_dimension.md) respectively. Require $X+Y$ to vanish on the selected diagonals and $X$ to vanish on the exterior squares. The intended bound for the dimension $d$ of such pairs is
```math
 2m+s\le2012+E+d,\qquad 16m+7r\le7816+8d .
```
Thus $8d\le999+7r$ would give $m\le550$. In particular $d\le124$ suffices for any triangle. The cost term can be reduced by omitting inactive prescriptions or requiring zero on only a subset of the exterior squares. For example, using only $e$ exterior squares costs $e$ in place of $E$. With $s\ge1260$, the target for $m<450$ becomes $e+d\le147$. This requires a bound on the enlarged space.

The first objective is an integral decomposition. If $W=X+Y$ is integral, then $X$ and $Y$ should already be integral. In fact
```math
  [A,[A,W]]=49 X,\qquad
  W_{ij}-W_{uv}=2X_{ij}
```
when $ij,uv$ are the two diagonals of a square. Thus both $49X$ and $2X$ are integral, and $49-24\cdot2=1$. The conditions on the selected diagonals become independent of the choices modulo two. Higher powers of two can distinguish the choices. The aim is to bound $d$ by the dimension of binary solutions which lift to a chosen modulus. All estimated upper bounds on these lifting dimensions are separate questions.

## Cost over an arbitrary even modulus

Write $A$ for the adjacency matrix and use $X$ for the signed square matrix and $Y$ for the matrix constant on opposite diagonals. Both are symmetric and vanish on edges and the diagonal. The two equations are
```math
 P=AX+XA+X=0,\qquad Q=AY-YA=0.
```
Write $d(s)$ for the chosen ordered pair on a square $s$ and $L$ for any family of additional readings. Impose
```math
 (X+Y)_{d(s)}=0\quad(s\text{ inactive}),\qquad X_{d(s)}=0\quad(s\in L).
```
For a natural number $k$, define $d_k$ as the dimension over $\mathbb F_2$ of the space of **sums** $X+Y\bmod 2$ coming from these equations over $\mathbb Z/(2k)$. At $k=0$ the ring is $\mathbb Z$. The dimension decreases weakly under divisibility, so $d_{2k}\le d_k$.

The integral splitting above is exact. The rational space of sums has dimension $2m+67$. Each reading costs at most one dimension and the inactive set has $2079-s$ elements. An integral basis of the saturated kernel stays independent after reducing modulo two, and each integral sum yields an integral pair. Thus
```math
 2m+s\le2012+|L|+d_k,\qquad 4m+r\le1504+2(|L|+d_k).
```
In particular $2(|L|+d_k)\le699+r$ implies $m\le550$ and $2(|L|+d_k)\le295+r$ implies $m<450$. These cost estimates hold even for an arbitrary map $d$ to ordered pairs. For $L$ all exterior squares the incidence estimate $8E+3r\le1800$ gives
```math
 16m+7r\le7816+8d_k.
```
The rank hypothesis $8d_k\le999+7r$, or just $d_k\le124$, therefore suffices for $m\le550$. None of these rank hypotheses has been established on 99 vertices.

When $d$ chooses a diagonal of each square and $L$ is the exterior family, $d_1$ is exactly the dimension $z$ in [the exterior test](boundary_turns.md#reading-only-exterior-squares). Indeed over $\mathbb F_2$ the sum $w$ has support on the active squares and determines the two pieces as
```math
 X=Dw,\qquad Y=w+Dw,\qquad Dv=Av+vA .
```
The equal-diagonal condition on $Dw$ is precisely $Tw=0$. Conversely $D^2=D$ and these formulas give a solution for every dependency with the required exterior zeros. All choices of $d$ then give the same answer. The earlier bound using $z$ has a smaller constant by 352 in the inequality for $16m$. The new bound wins when more than $44+2\delta$ dimensions disappear in passing from $d_1$ to $d_k$, where $\delta$ is the excess binary dimension of the signed space.

## A single matrix equation

For any commutative ring the equation $P+Q=0$ already implies $P=Q=0$ for the matrices above. The proof only needs symmetry of $X$ and the stated symmetry, support and equal-diagonal conditions on $Y$.

In fact $P^\top=P$ and $Q^\top=-Q$ imply $2Q=0$. The identity $A^2+A=12I+2J$ gives
```math
 AP-PA=2[J,X],\qquad AQ+QA+Q=2[J,Y].
```
Adding and using $P=-Q$ gives $Q=2[J,X+Y]$. Its $ij$ entry is the difference of the doubled row sums at $j$ and $i$. For $ij$ an edge, $Q_{ij}=0$ already follows by matching neighbors on the squares through $ij$. Both endpoints and the common neighbor contribute zero. Connectivity makes all doubled row sums equal. This proves $Q=0$ without cancelling a factor of two.

If $W=X+Y$ and $W^*$ interchanges the two diagonal values of each square, the same equation is $`AW-W^*A+X=0`$. This is an equation in the original ring. Using $`2X=W-W^*`$ to eliminate $X$ by multiplying through by two can lose information over the even moduli.

## Verification

The builds `lake build +Conway99.DiagonalLiftTargets` and `lake build +Conway99.DiagonalLiftCancellation` passed. Two exports covering 36 and 20 declarations passed `leanchecker-paranoid`. Each declaration reported only `propext`, `Classical.choice` and `Quot.sound`. Two independent readers compared the principal statements and definitions with [Problem 2](https://oeis.org/A248380/a248380.pdf).

- [Integral](../lean/Conway99/DiagonalLiftIntegral.lean), [space](../lean/Conway99/DiagonalLiftSpace.lean) and [choices](../lean/Conway99/DiagonalLiftChoices.lean) give `diagonalLift_integral`, `diagonalLift_space_dim` and `diagonalLift_cost`.
- [Laws](../lean/Conway99/DiagonalLiftLaws.lean), [change of ring](../lean/Conway99/DiagonalLiftChange.lean), [reduction](../lean/Conway99/DiagonalLiftReduction.lean) and [targets](../lean/Conway99/DiagonalLiftTargets.lean) give `diagonalLift_integer`, `diagonalLift_reduction`, `diagonalLift_crossing` and `diagonalLift_uniform`.
- [Binary](../lean/Conway99/DiagonalLiftBinary.lean), [reading](../lean/Conway99/DiagonalLiftReading.lean) and [identification](../lean/Conway99/DiagonalLiftIdentification.lean) give `diagonalLift_decreasing` and `diagonalLift_initial_dimension`. [Separation](../lean/Conway99/DiagonalLiftSeparation.lean) and [cancellation](../lean/Conway99/DiagonalLiftCancellation.lean) give `diagonalLift_separate`.

## Lifting diagnostic on fixed examples

The following calculation is outside Lean. Use triangle index zero and all exterior tests. Choose integral representatives with the signs on the two diagonals exact. If $P,Q$ vanish modulo $2^i$, put $Z=(P+Q)/2^i\bmod 2$. For the two correction vectors $a,b$ added at place $2^i$, let $u=a+b$. The equation is $a=Z+Du$ with $u$ supported on active squares. Requiring $a$ to have equal diagonal values on squares and to vanish on the exterior uses the same left side as the initial binary system. The implementation also checks $DZ=Q/2^i\bmod 2$, and checks both original equations on each lifted generator. When an old direction cannot lift, its double stays among the generators for the next step. The reported dimension counts only the image modulo two.

The entries run through moduli $2,4,8,16,32$. The first choice uses the stored diagonal order. The inner choice selects more vertices of the closed neighborhood, choosing the second diagonal on ties. The outer choice gives exactly the complementary selection, equivalent by negating $Y$. The center choice favors vertices of the original triangle, choosing the first on ties. On these examples the center and first columns agreed.

| Graph | First | Inner |
|---|---|---|
| G1 | 55, 14, 3, 3, 3 | 55, 24, 3, 3, 3 |
| G2 | 54, 14, 5, 3, 3 | 54, 14, 13, 13, 13 |
| G3 | 14, 2, 1, 1, 1 | 14, 2, 1, 1, 1 |
| G4 | 15, 2, 1, 1, 1 | 15, 2, 1, 1, 1 |
| G5 | 6, 0, 0, 0, 0 | 6, 0, 0, 0, 0 |
| G6, G7, G8 | 5, 0, 0, 0, 0 | 5, 0, 0, 0, 0 |

An early implementation reduced the two representatives independently, losing the exact sign on inactive squares before computing $Z$. This gave a spurious zero for the inner choice in G1. The corrected calculation restores the sign before every lift. A second calculation using the full sparse matrix of $P,P+Q$ and [column reduction](../experiments/square_lifts.py) reproduced G1 inner and G2 first through modulus sixteen. Run with `1 --depth 4 --modes inner --direct` and `2 --depth 4 --modes first --direct` respectively. None of these comparisons provides a bound for a graph on 99 vertices.
