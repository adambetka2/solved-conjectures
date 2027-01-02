# Reversal on the 3-eigenspace

The question is [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), with [the same locked negation](../../lean/Conway99/TransportEnergy.lean) as in [square transport energy](transport_energy.md). The following is a necessary condition, with no hypothesis on automorphisms.

## Statement

Let $A$ be the adjacency matrix of an $\mathop{\mathrm{srg}}(99,14,1,2)$. Let $E$ and $F$ denote its rational eigenspaces for $3$ and $-4$, respectively. Arbitrarily order the vertices of each triangle $L$ as $x,y,z$. Write
```math
  B_L=[e_x-e_z,\ e_y-e_z],\qquad
  J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
  W_L=B_LJ_2B_L^t .
```
Thus $W_L$ gives $+1$ to $xy,yz,zx$ and $-1$ to their reversals. In $W=\sum_L \epsilon_L W_L$ take each sign in $`\{1,-1\}`$. In the [Lean definitions](../../lean/Conway99/TriangleFrame.lean) the set $s$ consists of the triangles with negative sign.

* For every choice of the signs, compressing $W$ to $E$ gives an invertible skew form. See [Corners.whole_injective](../../lean/Conway99/PlaneTransfer.lean) and [Corners.odd_det](../../lean/Conway99/PlaneParity.lean).
* For every initial ordering, there exist a sign choice and a triangle $L$ with $\epsilon_L=1$ such that replacing its coefficient by $t=b/a$ makes the compression singular. Here $a$ is odd, $b$ is even and $|b|<|a|$. This is the unique rational singular value of the coefficient at this particular $L$ with the other coefficients fixed.
* The kernel of the compression at that coefficient has dimension two. The modified skew matrix takes the kernel injectively into $F$. Restricting the two generating columns to differences on the three vertices of $L$ also has rank two.

These are the rational interpretations of the integral identities in [plane_transfer](../../lean/Conway99/PlaneTransfer.lean). The theorem uses $aW+(b-a)W_L$ and integer column vectors. Clearing denominators gives the rational statements. The generators need not be a basis of the saturated integral lattice. The identities permit $b=0$.

## Inverse and sign

This argument uses two ideas from the requested results. As in [Gromov 42](../../../conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md), solve a linear equation and test the remaining obstruction on a space of smaller dimension. As in [3.A](../../../conjectures/solved/gromov-3a-controlled-curvature/PROOF.md), follow a sign under reversal. Here one can keep the calculation integral. The sign belongs to a square root of a determinant ratio. The determinant itself has equal values at the two ends of the reversal.

Use the all-ones matrix $J$ and put
```math
 C=3I-A,\quad R=11A+44I-2J,\quad M=C+RWR,\quad D=\det M.
```
The graph equation $A^2=12I-A+2J$ implies $CR=RC=0$ and $R^2=77R$. Thus $R$ is 77 times the projection onto $E$. The term $C$ is invertible on its orthogonal complement. [SpectralPlane](../../lean/Conway99/SpectralPlane.lean) proves the identities needed to separate these actions.

Modulo two, $W=A$ because every edge lies on exactly one triangle, $R=A$ and $A^2=A$. Consequently $M=I$ modulo two, and $D$ is odd. This uses [FaceWeights](../../lean/Conway99/FaceWeights.lean), which also counts the 231 triangles.

For any $L$ put $U=RB_L$ and $X=\mathop{\mathrm{adj}}(M)U$. We have
```math
 MX=DU,\qquad CX=0,\qquad RX=77X,\qquad U^t X=-aJ_2
```
for an integer $a$. The last matrix is skew since $M$ restricts to a skew operator on $E$. Modulo two $X=U$, and $(U^tU)_{21}=77\cdot33=2541$ is odd. Hence $a$ is odd. See [PlaneParity](../../lean/Conway99/PlaneParity.lean) and [SingularPlane](../../lean/Conway99/SingularPlane.lean).

Flipping $L\notin s$ replaces $M$ by $M'=M-2UJ_2U^t$. The rank-two [determinant calculation](../../lean/Conway99/PlaneUpdate.lean) gives
```math
  (\det M') D = (D-2a)^2 .
```
Set $r=D-2a$. The signed factor $r/D$ is never zero and its square is the determinant ratio. Since both $a$ and $D$ are odd, $r\equiv-D\bmod 4$.

Suppose every flip adding a triangle to $s$ has $r/D>0$. Reverse all 231 signs, one at a time. The product of the factors has square one since the final matrix is the transpose of the initial matrix. Positivity would give product one. But each ratio of odd integers reduces to $-1$ modulo four, so the product reduces to $-1$. [odd_reversal](../../lean/Conway99/OddReversal.lean) proves the contradiction by induction without dividing or listing orientations. Hence some flip has $D(D-2a)<0$, equivalently $|a-D|<|a|$. Take $b=a-D$. This is [Corners.reversal](../../lean/Conway99/TriangleReversal.lean).

## The singular plane

For $H=aW-DW_L$ we have $RHX=0$, since $RWRX=DU$ and $UJ_2U^tX=aU$. Also $77 B_L^t X=-aJ_2$, so $77\mid a$ and $X$ has independent columns. [PlaneKernel](../../lean/Conway99/PlaneKernel.lean) gives the inverse on any additional candidate column $Z$. If $CZ=0$ and $R(mW+(n-m)W_L)Z=0$, then
```math
 m D Z=(m-n)XJ_2U^tZ.
```
For $m\ne0$ and $Z\ne0$, multiplication by $U^t$ yields $mD=(m-n)a$, or $mb=na$. At $m=a,n=b$ the formula reduces to $aZ=XJ_2U^tZ$.

Define $Y=77WX-DB_L$. Then $RY=JY=0$, so $AY=-4Y$, and $77HX=aY$. Modulo two,
```math
  Y=(A-I)B_L.
```
Choose one neighbor of $x$ outside $L$ and one of $y$ outside $L$. Neither sees a second point of $L$. The two corresponding rows of $Y$ form the identity modulo two. Hence $Y$ has a nonzero minor of order two. See [PlaneImage](../../lean/Conway99/PlaneImage.lean) and [TransferRank](../../lean/Conway99/TransferRank.lean).

## Scope

The loss of invertibility occurs between two choices of signs. It does not force any singularity at a whole choice. In fact the modified operator on the plane satisfies $[A,H]X=-7HX\ne0$. Thus the plane by itself does not solve the commuting equation required by [square transport](../square_transport.md). The graph question stays open.

## Verification

A fresh reviewer checked the statements and definitions without reading the proofs. The following eight roots use only the standard axioms. The kernel accepted the joint export.

```sh
lake build +Conway99.PlaneTransfer
lake env lean --stdin <<'LEAN'
import Conway99.PlaneTransfer
#print axioms Conway99.Transport.plane_transfer
#print axioms Conway99.Transport.singular_plane
#print axioms Conway99.Transport.Corners.whole_injective
#print axioms Conway99.Transport.Corners.odd_det
#print axioms Conway99.Transport.corners_exist
#print axioms Conway99.Transport.Corners.reversal
#print axioms Conway99.Transport.Corners.red_axis
#print axioms Conway99.Transport.Corners.transfer_parity
LEAN
lake env leanexport Conway99.PlaneTransfer -- \
  Conway99.Transport.plane_transfer \
  Conway99.Transport.singular_plane \
  Conway99.Transport.Corners.whole_injective \
  Conway99.Transport.Corners.odd_det \
  Conway99.Transport.corners_exist \
  Conway99.Transport.Corners.reversal \
  Conway99.Transport.Corners.red_axis \
  Conway99.Transport.Corners.transfer_parity > /tmp/plane_transfer.export
lake env leanchecker-paranoid --from-export /tmp/plane_transfer.export
```
