# Joint trace on square weights

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/TransportEnergy.lean) unchanged. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. For every finite graph with Mathlib parameters $99,14,1,2$ seek the upper bound $m\le333$ on the [square space](square_correspondence.md) over the rationals. A lower bound of 334 would then rule out the graph. The current [bounds](diagonal_moves.md) are 287 and 885.

An intermediate target is $m\le876$. In the notation of [the two-endpoint calculation](diagonal_moves.md) estimate $2\mathop{\mathrm{tr}}(ZT)+\mathop{\mathrm{tr}}(T^2)$ using the overlap with the reflected shift of an impulse. Then combine $T$ and $Z$ before applying the rank estimate. The two operators need not commute.

## Correlation

Write $\langle X,Y\rangle=\mathop{\mathrm{tr}}(XY)$ and $\mathcal B(X,Y)=\mathop{\mathrm{tr}}(XAY(A+I))$. Here $d$ is the impulse of a square and $W=Ld-2Td$ is its reflected shift. On the full matrix space,
```math
 A(LX)(A+I)=12 LX+2(JX(A+I)+AXJ).
```
The three values $\langle d,Ld\rangle=4$, $\ell(d)^t\ell(d)=4$ and $\ell(d)^t A\ell(d)=-8$ give $\mathcal B(d,Ld)=24$. For opposite-sign matrices $X,Y$ we have
```math
 2\mathcal B(X,Y)=2\langle ZX,Y\rangle+\langle TX,Y\rangle-\langle X,Y\rangle .
```
Apply this with $X=d$, $Y=Td$. The [reflected impulse estimate](../../lean/Conway99/ReflectedOverlap.lean) gives $16\le\mathcal B(d,W)$ and hence
```math
 2\langle Zd,Td\rangle+\langle Td,Td\rangle
 =28-\mathcal B(d,W)\le12.
```
This is [joint_energy](../../lean/Conway99/JointTrace.lean). Taking the operator trace gives $2\mathop{\mathrm{tr}}(ZT)+\mathop{\mathrm{tr}}(T^2)\le6237$.

## Rank bound

Let $D$ project onto the 44 negative vertex directions, and write $Q=f(Z+12P)+gT+lD$. Over the rationals, assume $0\le g\le f$. Since $TD=9D$ and $\mathop{\mathrm{tr}}(T^2)\ge27027$,
```math
\begin{aligned}
 \mathop{\mathrm{tr}}Q &=20790f+2079g+44l,\\
 \mathop{\mathrm{tr}}(Q^2)&\le(\mathop{\mathrm{tr}}(Z^2)+199584)f^2
 +29106fg+27027g^2\\
 &\quad +(1056+2\mathop{\mathrm{tr}}(DZ))fl+792gl+44l^2.
\end{aligned}
```
This uses the lower bound on $\mathop{\mathrm{tr}}(T^2)$ with coefficient $-g(f-g)$. For every rational $z$, [square_rank_test](../../lean/Conway99/JointRank.lean) gives $2z\mathop{\mathrm{tr}}Q-\mathop{\mathrm{tr}}(Q^2)\le z^2(2079-m)$. The operator kills the square space and is self-adjoint on the opposite-sign matrices.

The choice $(f,g,l,z)=(3,1,117,58)$ gives $\mathop{\mathrm{tr}}Q=69597$ and $\mathop{\mathrm{tr}}(Q^2)\le4029615$ from the [two-endpoint estimates](diagonal_moves.md). This forces $2079-m\ge1203$ after rounding.

The statement [joint_upper](../../lean/Conway99/JointRank.lean) gives $m\le876$. The target of 333 remains open. Run `lake build +Conway99.JointRank` for the targeted build. The eight statements from `shift_overlap` through `joint_upper` in the [audit](../../lean/Conway99/Audit.lean) passed blind statement review. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. Their joint export passed `leanchecker-paranoid --from-export`.

## Vertex correction

Under the same graph hypothesis, test whether the trace on the 44 negative directions can be lowered from $-1538$ to $-4774/3$. Subtract an edge term from the skew matrix before applying the row sum inequality. This would give $m\le865$ from the joint estimate.

Write $K=AX-XA$, $f=X\mathbf1$, and $W_{ij}=A_{ij}(f_i-f_j)/2$. For any opposite-sign matrix $X$ the [slope identities](../../lean/Conway99/SlopeEnergy.lean) give
```math
 \mathop{\mathrm{tr}}(KW)=4 f^tf,\qquad
 \mathop{\mathrm{tr}}(W^2)=-f^tW\mathbf1 .
```
Indeed $P[A,W]=Bf$ and $\mathop{\mathrm{tr}}(X B f)=-4 f^tf$. If $Af=-4f$ then $K\mathbf1=-18f$ and $W\mathbf1=9f$. Apply the [skew row sum estimate](diagonal_moves.md#removing-vertex-directions) to $K+8W/81$ to get
```math
 81\mathop{\mathrm{tr}}(K^2)\le -536 f^tf .
```
On the range of $D$ we have $TX=9X$ and $4f^tf=135\mathop{\mathrm{tr}}(X^2)$. Using the commutator identity from the same calculation now gives $\langle X,ZX\rangle\le -217\langle X,X\rangle/6$. Consequently $\mathop{\mathrm{tr}}(DZ)\le-4774/3$. With $(f,g,l,z)=(3,1,121,58)$ in the joint rank bound this gives $\mathop{\mathrm{tr}}Q=69773$ and $\mathop{\mathrm{tr}}(Q^2)\le4011711$.
The statement [slope_upper](../../lean/Conway99/SlopeEnergy.lean) gives $m\le865$. With [edge_gap_bounds](edge_gap.md) the current interval is $288\le m\le865$. Run `lake build +Conway99.SlopeEnergy +Conway99.EdgeGap`. The six statements from `slope_square` through `slope_upper` in the [audit](../../lean/Conway99/Audit.lean) passed blind statement review. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The joint export with the preceding eight statements passed `leanchecker-paranoid --from-export`.
