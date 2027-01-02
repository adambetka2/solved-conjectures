# Pair rigidity

For [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) assume a graph with adjacency matrix $A$ and parameters $(99,14,1,2)$. The [locked target](../../lean/Conway99/TransportEnergy.lean) is still open. The following calculations answer one question about the [square inverse](square_inverse.md). Can its local commuting matrices be combined to remove their nonedge entries?

## Result

Let $W$ be any nonzero integral skew matrix supported on edges, with row sums zero and constant values around each directed triangle. Equivalently, on each triangle it is an integral multiple of one of the two cyclic orientations. Put
```math
C_W=12W+(A+I)W(A+I).
```
For $R$ setting the diagonal and the edges to zero, [extension_energy](../../lean/Conway99/ExtensionEnergy.lean) proves
```math
A C_W=C_W A,\qquad \|R C_W\|_F^2>12\|W\|_F^2 .
```
For a cyclic orientation, $W$ has 1,386 entries of absolute value one. Then [orientation_cost](../../lean/Conway99/OrientationCost.lean) gives $`\|R C_W\|_F^2>16\,632`$. Both norms count ordered entries. These bounds apply to this particular linear construction. They are necessary conditions for a graph and give no incompatible upper bound.

## Recovering a row from pairs

Use the [definitions](../../lean/Conway99/PairField.lean)
```math
F X=R(XA),\qquad H X=XA-F X,\qquad T X=F^2X+2FX .
```
They act on rows of matrices. For an integral matrix $Z$ supported on edges with zero row sums, $K=F Z$ has the form
```math
K_{xy}=Z_{xu}+Z_{xv}
```
whenever the distinct nonneighbors $x,y$ have common neighbors $u,v$. Every pair of neighbors of $x$ on different triangles arises this way. Given $u$, choose $v,w$ so that all three lie on different triangles through $x$. Adding the two pair sums involving $u$ and subtracting the third recovers $2Z_{xu}$.

Suppose $K^t=K$ and $AK+KA=-K$. Then [pair_rigidity](../../lean/Conway99/PairRigidity.lean) proves $Z=0$. To see this, write $D=H Z+Z$, an edge matrix. On a triangle $xyu$,
```math
D_{xy}=Z_{xy}+Z_{xu}=D_{xu}.
```
The row sums give $(ZA+Z)A=12Z$, so $KA=12Z-DA$. Transposition and the exchange law give
```math
K=DA+(DA)^t-12(Z+Z^t).
```
At $xy$ the left hand side vanishes and $`(DA)_{xy}=D_{xu}=D_{xy}`$. Combining the three edge equations gives the [error formula](../../lean/Conway99/PairExchange.lean)
```math
D_{xy}=6(Z_{xy}+Z_{yx}+Z_{xu}+Z_{ux}-Z_{yu}-Z_{uy}).
```
If $d$ divides every entry of $Z$, then $6d$ divides every entry of $D$ and hence of $K$. Recovery from three pair sums shows that $3d$ divides every entry of $Z$. Starting with $d=1$ gives divisibility by every power of three and proves the assertion.
