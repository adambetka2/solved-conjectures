# Kernels at the singular crossings

For [Conway’s Problem 2](https://oeis.org/A248380/a248380.pdf), assume a graph with parameters $(99,14,1,2)$. The sign choices below may differ from one crossing to another.

## Statement

Let $A$ be the adjacency matrix of an $\mathop{\mathrm{srg}}(99,14,1,2)$ and $E=\ker(A-3I)$ over $\mathbb Q$. Order the vertices of each triangle $L$ arbitrarily as $x,y,z$. As in [plane transfer](plane_transfer.md) write
```math
  B_L=[e_x-e_z,\ e_y-e_z],\qquad
  J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
```
Let $Q$ be a matrix whose columns form a basis of $E$. Put
```math
  U_L=Q^tB_L,\qquad w_L=U_LJ_2U_L^t,\qquad C(t)=\sum_L t_Lw_L .
```
A pair $(L,t)$ is a *crossing* if $`t_M\in\{1,-1\}`$ for every triangle $M\ne L$, $t_L$ is rational with $-1< t_L<1$, and $\det C(t)=0$. The value $t_L=0$ is allowed.

[crossing_span](../../lean/Conway99/CrossingSpan.lean) proves, for every such graph, every ordering of the vertices of each triangle and every $Q$,
```math
  \mathop{\mathrm{span}}\nolimits_{\mathbb Q}\{\,Qv:\ C(t)v=0\text{ for some crossing }(L,t)\,\}=E .
```
[crossing_functional](../../lean/Conway99/CrossingSpan.lean) is the dual form. A linear functional on $E$ that vanishes on the kernel at every crossing is zero. [frame_exists](../../lean/Conway99/CrossingSpan.lean) supplies a matrix $Q$ for every graph.

The definitions are in [CrossingFrame](../../lean/Conway99/CrossingFrame.lean), apart from the proof. The orderings are the structure `Corners` of [TriangleFrame](../../lean/Conway99/TriangleFrame.lean), and $E$ is Mathlib's eigenspace of the rational adjacency matrix for the value $3$.

[plane_transfer](../../lean/Conway99/PlaneTransfer.lean) gives one crossing. The present statement concerns all of them together. Different crossings may use different signs of the other triangles.

## Invertibility at the signs

For a set $s$ of triangles let $C_s$ be $C(t)$ with $t_L=-1$ on $s$ and $t_L=1$ elsewhere. Then $C_s=Q^tW_sQ$ where $W_s=\sum_L t_LB_LJ_2B_L^t$. Suppose $C_sv=0$ and put $x=Qv$. Then $W_sx$ is orthogonal to $E$. Let $J$ be the all-ones matrix. The rows of $R=11A+44I-2J$ lie in $E$, so $RW_sx=0$. Clear the denominators of $x$ and apply [Corners.whole_injective](../../lean/Conway99/PlaneTransfer.lean), whose proof is a parity argument. This gives $x=0$ and then $v=0$. Hence $\det C_s\ne0$ for every $s$. See [Corners.sheet_regular](../../lean/Conway99/CrossingSpan.lean).

This is the only step that uses the graph. The rest is [kernels_span](../../lean/Conway99/CrossingKernels.lean), which holds for any finite family of matrices $U_L$ with two columns for which all $C_s$ are invertible.

## One reversal

Let $C$ be skew and invertible and let $U$ have two columns. The matrix $U^tC^{-1}U$ is skew of order two, so $J_2U^tC^{-1}U=gI$ for a rational $g$. For every rational $r$
```math
  (C+rUJ_2U^t)\,C^{-1}U=(1+rg)\,U,\qquad
  \det(C+rUJ_2U^t)=(1+rg)^2\det C .
```
Take $C=C_s$, $U=U_L$ with $L\notin s$ and $r=-2$. With $\rho=1-2g$ this gives
```math
  \det C_{s\cup\{L\}}=\rho^2\det C_s,\qquad
  C_{s\cup\{L\}}^{-1}U_L=\rho^{-1}\,C_s^{-1}U_L ,
```
and $\rho\ne0$. The number $\rho$ is the ratio of the Pfaffians at the two ends. Its sign is read from the action on $U_L$ because the determinant ratio only gives $\rho^2$.

If $\rho<0$ then $g>\tfrac12$. Replace the coefficient of $L$ by $t_L=1-1/g$, which lies strictly between $-1$ and $1$. The factor $1+rg$ vanishes at $r=-1/g$. So this is a crossing and every column of $C_s^{-1}U_L$ is in its kernel. See [crossing_kernel](../../lean/Conway99/CrossingKernels.lean).

## The sum over all signs

There are positive rational numbers $q_s$ with $q_s^2\det C_\varnothing=\det C_s$. They are products of the $|\rho|$ met when the elements of $s$ are added one at a time. They play the role of $|\mathop{\mathrm{Pf}}C_s|$ up to a common factor, and no Pfaffian has to be defined. Positivity gives $`q_{s\cup\{L\}}=|\rho|\,q_s`$.

For every vector $x$ and every $s$, with $t_L$ the signs belonging to $s$,
```math
  x=\sum_L t_L\,C_s^{-1}w_Lx .
```
Multiply by $q_s$ and add over all $s$. For a fixed $L$ join each $s$ not containing $L$ to $`s\cup\{L\}`$. The two terms add to
```math
  q_s\Bigl(1-\frac{|\rho|}{\rho}\Bigr)C_s^{-1}w_Lx .
```
This is zero for $\rho>0$. For $\rho<0$ it is $2q_sC_s^{-1}w_Lx$, a combination of the columns of $C_s^{-1}U_L$ and hence a vector in the kernel at a crossing. Therefore $\bigl(\sum_sq_s\bigr)x$ lies in the span of the kernels. The coefficient is positive, so $x$ does too. This argument pairs terms symbolically.

## Scope

The conclusion also holds for a single plane with $U=I_2$. In that case the only crossing is at zero. A contradiction for Conway would require an additional graph constraint. The proof does not give a basis of kernel planes sharing one orientation.

## Verification

```sh
lake build +Conway99.CrossingSpan
lake env lean --stdin <<'LEAN'
import Conway99.CrossingSpan
#print axioms Conway99.Transport.crossing_span
#print axioms Conway99.Transport.crossing_statement
#print axioms Conway99.Transport.crossing_functional
#print axioms Conway99.Transport.frame_exists
#print axioms Conway99.Transport.crossing_kernel
#print axioms Conway99.Transport.kernels_span
#print axioms Conway99.Transport.Corners.sheet_regular
LEAN
```
