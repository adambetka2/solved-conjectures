# Tensor relations

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](vertex_families.md) · [Next](period_signs.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Relations independent of the local rules

There are further equations on the family readings. Write $k$ for the dimension of the [edge kernel](../../lean/Conway99/EdgeKernel.lean). For every member $b$ of that kernel one has
```math
 \sum_{ij\ \mathrm{edge}} b_{ij}g_{ij}=0\quad\text{in }F.
```
Indeed $b$ is symmetric, has zero diagonal and row sums and has $P_E bP_E=0$. Hence
```math
 \sum_{ij\ \mathrm{edge}} b_{ij}(u_i-u_j)(u_i-u_j)^t=-P_E bP_E=0 .
```
Apply the bilinear map $(u,v)\mapsto P_F X(u)v$ to this tensor identity.

**Proposition.** At least $40k$ scalar equations from these vector equations are independent on the $28875$-dimensional space of local readings. In particular $d\ge40k$.

**Proof.** Write $`D_T=\mathop{\mathrm{span}}\{v_j:j\in T\}`$ for a triangle. There is a rational quotient $\pi:F\to\mathbb Q^4$ such that
```math
 \dim \pi D_T=3,\qquad
 \bigcap_{T\ni i}\pi D_T=\mathbb Q\pi v_i .
```
To verify this choose three triangles through each vertex. Their seven projected vertex vectors in $F$ are independent. Indeed $v_a$ for $a\in N(i)$ are independent by the neighborhood calculation and $-4v_i=\sum_{a\sim i}v_a$. For any one of these seven-vector sets separately, we can map the center to the first coordinate vector and the three pairs to $(e_2,e_3),(e_2,e_4),(e_3,e_4)$. Their three spans intersect precisely in the first line. This proves that the required rank conditions impose nonvanishing of finitely many nonzero polynomials on the quotient map. For the intersection condition use independence of the three normals to the three hyperplanes, computed by minors. A product of nonzero polynomials is nonzero and the rationals are infinite, so all conditions, including rank three on every triangle, can hold simultaneously.

Let $L=\ker\pi$, of dimension forty. Consider a putative dependence among the equations paired with arbitrary vectors of $L$. Its coefficients are an $L$-valued edge weight $f_{ij}$ with zero sums at vertices, a tensor in $\mathrm{edgeKernel}\otimes L$. Pair it just with the local readings with $h=0$ and all three triangle coordinates zero on every edge. These are precisely the kernel of the correction map used in the dimension calculation. Thus there are $a_i\in F$ with
```math
 f_{ij}-a_i-a_j\in D_{T(ij)}
```
by taking the adjoint of the correction map. Projecting shows that $\pi a_i+\pi a_j\in\pi D_T$ for all edges of $T$, hence $\pi a_i\in\pi D_T$ for every $T$ through $i$. We may subtract a multiple of $v_i$ from $a_i$ to arrange $a_i\in L$. Then $L\cap D_T=0$ gives $f_{ij}=a_i+a_j$. The zero sums give $(14I+A)a=0$, so $a=0$. This proves independence. $\square$

### A necessary tensor for exceeding 550

Use the tensor $V$ in the kernel of the family readings. If $m\ge551$, its space has dimension at least $879+40k$. For **each** vertex $i$ there is then a subspace of dimension at least $9+39k$ satisfying the two additional equations
```math
 \boxed{ V_{abi}=-V_{bai}\quad\text{for all }a,b,\qquad
 V_{iab}=0\quad\text{for all }a,b\in N(i). }
```
Here the subspace may depend on $i$.

Indeed $`(V_{abi}+V_{bai})_{ab}`$ belongs to the space of far symmetric $3$-eigenforms, of dimension $792+k$ by [`positive_far_rank`](../../lean/Conway99/BalancedPositive.lean). Killing it forces $`R_{ix}=0`$ at every $x$ by the contraction identities. On $N(i)$, therefore, the matrix $`(V_{iab})_{ab}`$ is skew, since its symmetric part consists of entries of $X^i$ on the closed neighborhood and the entire row $X^i e_i$ vanishes. The row sums are zero by $`V_{ia}\in F`$ and $V_{iai}=0$. Killing that last skew matrix costs at most $78$ equations. Subtraction gives the claim.

On this subspace both edge vectors
```math
 (V_{iaj})_{j}\in F_{N[i]},\qquad (V_{jia})_{j}\in E_{N[i]}
 \qquad(a\sim i)
```
vanish throughout the closed neighborhood. For the second vector use $V_{jia}=-V_{ija}$ for $j\sim i$. The cycle identity therefore applies to the first vector without any unknown entries on $N[i]$. A proof that this subspace has dimension at most $8+39k$ at even one vertex would suffice for the upper target. No such inequality is used here.

## What must change

Use the notation of [`period_rank` and `balanced_periods`](../../lean/Conway99/BalancedPeriods.lean). Write $p$ for the dimension of periods, $p_0$ for the radical on periods, $k$ for the dimension of the edge kernel and $s$ for the dimension of the silent skew edge weights. Then
```math
m=298+p-k,\qquad
b=67+p+p_0+s-2k=m-231-k+s+p_0.
```
The [edge result](../../lean/Conway99/EdgeNine.lean) and [boundary comparison](../../lean/Conway99/BoundaryRank.lean) give $0\le s\le k\le9$. It follows that
```math
\begin{aligned}
450\le m\le550 &\iff 152\le p-k\le252,\\
450\le b\le550 &\iff 383\le p+p_0+s-2k\le483 .
\end{aligned}
```
In particular the first interval by itself gives only $210\le b\le580$, since $0\le p_0\le p$. To require both, one must have $2m-529+s\ge450$, hence $m\ge485$, and $p_0\ge681-m+k-s$. At $m=550$ this last condition already asks for at least 131 dimensions in the radical.
