# Square links from the inverse

This continues [the reversal calculation](plane_transfer.md) for [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf). The target remains [nonexistence](../../lean/Conway99/TransportEnergy.lean). Assume a simple graph with parameters $(99,14,1,2)$ and any ordering of the vertices of each triangle. Two disjoint triangles are *linked* if some square has one side in each, in opposite positions. This detects a link without counting multiplicity.

## The two planes

Use the notation of [plane transfer](plane_transfer.md). Put $B_L=[e_x-e_z,e_y-e_z]$ for the ordered triangle $L=(x,y,z)$, $`Q=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$ and $W_L=B_L Q B_L^t$. For a set $s$ of reversed signs write
```math
W=\sum_L(-1)^{[L\in s]}W_L,\quad R=11A+44I-2J,\quad M=3I-A+RWR,\quad D=\det M.
```
Define
```math
U_L=RB_L,\qquad X_L=\mathop{\mathrm{adj}}(M)U_L,\qquad Y_L=77WX_L-DB_L .
```
The identities $AX_L=3X_L$ and $AY_L=-4Y_L$ hold for every $L$ and $s$. For $U_L^tX_L=-a_L Q$ the weight at $L\notin s$ that makes the compression of the modified skew form singular is $(a_L-D)/a_L$. Both $a_L$ and $D$ are odd. Only some choices of $s,L$ are known to put this weight in the interval $(-1,1)$.

For another triangle $N$, take the determinant of its two vertex differences in a two-column matrix $Z$,
```math
\mathcal A_N(Z)=\det(B_N^t Z).
```
For $L\ne N$, [Corners.detects](../../lean/Conway99/LinkedArea.lean) gives
```math
L\text{ linked to }N
\quad\Longleftrightarrow\quad
\mathcal A_N(X_L)\text{ odd}
\quad\Longleftrightarrow\quad
\mathcal A_N(Y_L)\text{ odd}.
```
Indeed the rows on the three vertices of $N$ are affinely independent over $\mathbb F_2$ exactly when they are distinct. See [TriangleArea](../../lean/Conway99/TriangleArea.lean). Off $L$, both matrices record the unique neighbor in $L$, with the three nonzero pairs of bits for $x,y,z$ and zero for no neighbor. For disjoint triangles the crossing edges are a matching, so distinct rows mean at least two crossing edges. If $N$ meets $L$, the two other points of $N$ record the same neighbor. See [ExteriorRows](../../lean/Conway99/ExteriorRows.lean) and [SquareContact](../../lean/Conway99/SquareContact.lean).

## What a flip changes

Write $H_{NL}=U_N^tX_L$ and $c_{LN}=\det H_{NL}=77^2\mathcal A_N(X_L)$. The [block identities](../../lean/Conway99/ResponseBlock.lean) give $H_{LN}=-H_{NL}^t$ and $c_{LN}=c_{NL}$. Prime the quantities after inserting $N\notin s$ into $s$. Then
```math
D H'_{FL}=D'H_{FL}+2H_{FN}Q H'_{NL}.
```
This follows by applying the original adjugate to the modified equation for $`X'_L`$. Taking $F=N$ gives $`(D-2a_N)H'_{NL}=D'H_{NL}`$. Taking $F=L$ and using $H_{LN}QH_{NL}=-c_{LN}Q$ now gives [Corners.variation_eq](../../lean/Conway99/LinkVariation.lean),
```math
(D-2a_N)(Da'_L-D'a_L)=2 D' c_{LN}.
```
Thus for distinct triangles the cross difference $Da'_L-D'a_L$ is $2\bmod 4$ precisely on links. In particular with $L,N\notin s$ flipping a linked triangle always changes the exceptional rational weight at $L$. The calculation does not give a converse for bare inequality of the two weights.

## Reading the direction

The determinant parity alone gives no direction. The rows still record the matching. For bits $p,q$, take their integral representatives in $`\{0,1\}`$ and replace the row by
```math
(p-2pq,\ q-2pq).
```
Call this operation $\ell$. It restores the three original rows of $B_L$ from their residues. On *every* vertex the [lift identities](../../lean/Conway99/LiftAction.lean) are
```math
\ell(X_L)=(A+2I)B_L,\qquad T_L=\ell(Y_L)=(A+I)B_L,\qquad AT_L=12B_L .
```
The last equation uses $A^2+A=12I+2J$. For each square $xuyvx$ with $x,u\in L$, [Corners.recovers](../../lean/Conway99/CornerLift.lean) gives
```math
(\ell(X_L)Q\ell(X_L)^t)_{vy}=(T_LQT_L^t)_{vy}=(W_L)_{xu}.
```
The parallel order is $vy$. The result holds whether or not a third crossing edge is present.

For $P_L=T_LQT_L^t$ one has $AP_LA=144W_L$. The [commuting extension](../../lean/Conway99/CommutingLift.lean)
```math
C_L=12W_L+P_L
```
is skew and commutes with $A$. Its entry at $xu$ is $`12(W_L)_{xu}`$ and at $vy$ it is $`(W_L)_{xu}`$. It also has entries on nonedges. The [energy calculation](pair_rigidity.md) tests whether adding such extensions can cancel these additional entries. Recovering a sign one square at a time does not give a parallel orientation of the graph.

A fresh reviewer checked the definitions and quantifiers without reading the proofs. The thirteen roots below reported only the standard axioms and the kernel accepted the export.

## Verification

The following commands build the targeted module, print the axioms and check a joint export.

```sh
lake build +Conway99.CommutingLift
lake env lean --stdin <<'LEAN'
import Conway99.CommutingLift
#print axioms Conway99.Transport.Corners.detects
#print axioms Conway99.Transport.Corners.variation_eq
#print axioms Conway99.Transport.Corners.variation_link
#print axioms Conway99.Transport.Corners.moves
#print axioms Conway99.Transport.Corners.coupling_symm
#print axioms Conway99.Transport.Corners.recovers
#print axioms Conway99.Transport.Corners.lift_inverse
#print axioms Conway99.Transport.Corners.conjugate
#print axioms Conway99.Transport.Corners.extension_commutes
#print axioms Conway99.Transport.Corners.extension_skew
#print axioms Conway99.Transport.Corners.extension_link
#print axioms Conway99.Transport.Corners.transfer_read
#print axioms Conway99.Transport.Corners.response_read
LEAN
lake env leanexport Conway99.CommutingLift -- \
  Conway99.Transport.Corners.detects \
  Conway99.Transport.Corners.variation_eq \
  Conway99.Transport.Corners.variation_link \
  Conway99.Transport.Corners.moves \
  Conway99.Transport.Corners.coupling_symm \
  Conway99.Transport.Corners.recovers \
  Conway99.Transport.Corners.lift_inverse \
  Conway99.Transport.Corners.conjugate \
  Conway99.Transport.Corners.extension_commutes \
  Conway99.Transport.Corners.extension_skew \
  Conway99.Transport.Corners.extension_link \
  Conway99.Transport.Corners.transfer_read \
  Conway99.Transport.Corners.response_read > /tmp/square_inverse.export
lake env leanchecker-paranoid --from-export /tmp/square_inverse.export
```
