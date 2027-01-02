# Parity and periods

## Question on 30 December 2026

For any finite simple graph with Mathlib parameters $(99,14,1,2)$, keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), with no symmetry assumption. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) still marks existence open. The [binary rank result](square_parity.md) gives $2m+r\le1968$ for the rational square dimension $m$. No sufficient lower bound for $r$ is known here.

Test whether $2m_2+r=1968$ over $\mathbb F_2$, with $m_2=\dim M_2$ as in the binary rank result. Identify the discrepancy between $m_2$ and $m$ before using the rank to estimate periods. The approach is to pair alternating matrices on unordered pairs and split the triangle coordinates by a projection. Compare this with the [period column proposal](period_split.md#columns-determine-periods). An independent $r\ge1170$ would force $m\le399$, and $r\ge1394$ would contradict the present lower bound.

These are research notes. No new statement in this file has been verified in Lean.

## Where equality should hold

Work in the $4851$-dimensional space $\Omega$ of symmetric zero-diagonal matrices over $\mathbb F_2$. Pair matrices by the dot product on **unordered** pairs. The sum over ordered pairs would be identically zero. Write $U$ for the 693 edge coordinates and $B$ for the 4158 nonedge coordinates. The square space $S$ of equal diagonals has dimension 2079 since the squares pair off the nonedges. Inside $B$ it equals its orthogonal complement. Thus $S^\perp=U\oplus S$ in $\Omega$.

Put $D(X)=AX+XA$. It is self-adjoint on unordered pairs, since moving one endpoint along an edge is reversible. Also $D^2=D$ by $A^2=A$. By [`finrank_binaryImage`](../../lean/Conway99/BinaryImage.lean), $\dim\mathop{\mathrm{im}} A=54$, leaving 45 dimensions in $\ker A$. Identify $u\wedge v$ with $uv^t+vu^t$. The operator $D$ acts by $Au\wedge v+u\wedge Av$, hence as the identity on mixed wedges and zero on the two pure parts. Consequently
```math
 \mathop{\mathrm{rank}}D=54\cdot45=2430,\qquad
 K=\ker D,\quad \dim K=2421,\quad K^\perp=\mathop{\mathrm{im}}D.
```

For $X\in S$, $D(X)$ vanishes on edges. At an edge $xy$ the common triangle contributes zero, and every remaining term at $x$ is paired with an equal term at $y$ by the opposite diagonal of the corresponding square. It follows that the kernel of [`turning`](../../lean/Conway99/ParityRank.lean) on $S$ consists of $X\in S$ such that $D(X)\in S$. Splitting $X$ into $X+D(X)$ and $D(X)$ gives
```math
 \ker(\mathrm{turning}|_S)=C_2\oplus M_2,\qquad C_2=S\cap K,\quad M_2=S\cap K^\perp.
```
Pairing $K$ with $S$ now gives
```math
 \dim(K\cap S^\perp)=2421-(2079-m_2)=342+m_2 .
```

Edge restriction of $K\cap S^\perp$ has kernel $C_2$. Its image is exactly the 231-dimensional space of weights constant on each triangle. Indeed, for an edge weight $b$ the value of $D(b)$ on an edge is the sum of the other two weights on its triangle, and at a nonedge it is the sum of the four sides of its square. Thus $D(b+X)=0$ with $X\in S$ forces triangle constancy. Conversely, for triangle-constant $b$, the matrix $b+D(b)$ is a commuting extension in $U\oplus S$ with edge restriction $b$.

These calculations give the proposed exact identities
```math
 \dim C_2=111+m_2,\qquad
 \boxed{r+2m_2=1968},\qquad
 r+2m=1968-2(m_2-m).
```
The inequality $r+2m\le1968$ already follows in Lean from `square_rank`. Equality in the binary calculation alone would give no larger lower bound for $r$.

## What the surfaces measure

Use the graph with the triangles and squares attached as faces. Let $\partial$ take a face to its boundary edges over $\mathbb F_2$, and write $\beta_1=595-\mathop{\mathrm{rank}}\partial$, since the graph is connected. Keep $\beta_1$ in the calculation. For example, Theorem 6.1 of [Kempton, Münch and Yau](https://arxiv.org/pdf/1710.01264#page=12) on cycle spaces excludes characteristic two.

A closed face chain is determined by its square coordinates, because each edge lies in just one triangle. The closed face chains have dimension
```math
 2079+231-\mathop{\mathrm{rank}}\partial=1715+\beta_1 .
```
For each nonedge $ij$, take the coefficients on squares in $`X\mapsto D(X)_{ij}`$ for $X\in S$, and add the four triangles on the sides of the square through $ij$. This is the chain $`z_{ij}`$ of [the surfaces proposal](square_parity.md#surfaces).

Here is a way to check closure. Let $s$ insert square values equally on both diagonals, $E$ take edge weights to square perimeter sums, and $\pi$ replace an edge weight by the sum of the three weights on its triangle. Then
```math
 D(b)=b+\pi b+s(Eb),\qquad D(s(Eb))=s(E\pi b)
```
by $D^2=D$. Reading the second identity at $ij$ says exactly that the pairing of the square part of $z_{ij}$ with $Eb$ equals the sum of the four triangle perimeters against $b$. Since this holds for every $b$, $\partial z_{ij}=0$.

The span of the $z_{ij}$ has dimension $2079-\dim C_2=1968-m_2$ by its square coordinates. Set $h=\dim(\ker\partial/\langle z_{ij}\rangle)$. Subtracting gives
```math
 m_2=253+h-\beta_1.
```
The sufficient targets are $h-\beta_1\le146$ for $m\le399$ and $h-\beta_1\le96$ for $m\le349$. This formulation does not require the individual spheres and prisms to generate every closed surface. Any classes outside their span count against the same budget.

## Which binary solutions lift

Give the two diagonals of each square opposite signs over the integers. For a vector $x$ on squares, let $X$ be this signed matrix and let $Lx$ record $AX+XA+X$ on both diagonals of each square. On edges the opposite signs cancel, and diagonal entries vanish by support. Thus $\dim_{\mathbb Q}\ker L=m$.

Write $b_s$ for the dimension over $\mathbb F_2$ of the reductions modulo two of solutions to $Lx=0\bmod 2^s$. The Smith form over the integers gives
```math
 b_1=m_2,\qquad b_s=m+\#\{i: d_i\ne0,\ 2^s\mid d_i\},
```
where $d_i$ are the Smith factors. In particular a flat step $b_s=b_{s+1}$ need not persist. If $\delta_s=b_1-b_s$ then even the known inequality gives
```math
 r+2\delta_s+2m\le1968 .
```
The sufficient thresholds for $r+2\delta_s$ are 1170 for $m\le399$, 1270 for $m\le349$ and 1394 for $m\le287$. The last one contradicts [`edge_gap_bounds`](../../lean/Conway99/EdgeGap.lean). This is separate from the [lifting problem on triangle labels](../triangle_lifts.md).

## Fixed examples on 243 vertices

Use [the eight graphs of Djematene](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex) as rebuilt in [`sister_graphs.py`](../../experiments/sister_graphs.py). Now there are 13365 squares, 891 triangles, and the two binary adjacency dimensions are 110 and 133. The counterpart of 111 is $29403-110\cdot133-13365-891=517$. Thus the predicted identity is $r+2b_1=12848$.

The $r$ column is from the full turning matrix in [`square_surfaces.py`](../../experiments/square_surfaces.py). The $b_s$ columns come independently from [`square_lifts.py`](../../experiments/square_lifts.py) applied to the signed equation. The last column is the [earlier numerical estimate](observation_budget.md#test-on-eight-graphs-with-243-vertices) over characteristic zero.

| Graph | $r$ | $b_1$ | $b_2$ | $b_3$ | $b_4$ | $b_5$ | $b_6$ | Estimated $m$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| G1 | 7568 | 2640 | 2640 | 2640 | 2640 | 2640 | 2640 | 2640 |
| G2 | 9678 | 1585 | 1573 | 1551 | 1534 | 1534 | 1534 | 1534 |
| G3 | 9648 | 1600 | 1589 | 1581 | 1580 | 1580 | 1580 | 1580 |
| G4 | 9218 | 1815 | 1793 | 1781 | 1781 | 1769 | 1769 | 1769 |
| G5 | 9672 | 1588 | 1562 | 1554 | 1536 | 1536 | 1536 | 1536 |
| G6 | 10228 | 1310 | 1307 | 1305 | 1305 | 1305 | 1304 | 1304 |
| G7 | 10344 | 1252 | 1252 | 1250 | 1250 | 1250 | 1250 | 1250 |
| G8 | 10188 | 1330 | 1327 | 1327 | 1327 | 1327 | 1327 | 1327 |

All eight satisfy the predicted identity in the computations. The boundary calculation gives $\beta_1=0$ in all eight. In G7 every binary direction survives modulo four, then two are lost modulo eight. In G6 a further direction disappears at 64 after three identical entries. A direct estimate for $r$ remains the more important problem. The largest observed $b_1-b_6$ is 52 among 13365 square variables. These examples give no universal lifting index or rank bound at 99.

The translation groups used here have odd order and exponent dividing three. The script checks the character exponents against multiplication in the group. It pairs the nontrivial conjugate characters, representing a cube root of unity by the matrix of multiplication by $t$ in the basis $1,t$ of $\mathbb Z[t]/(t^2+t+1)$. The group order is invertible modulo $2^s$. Within each block, retain the independent columns modulo two, eliminate the other columns by addition, divide the even residual columns by two and repeat with the retained columns. At stage $s$ the count of residual columns is $b_s$. The signs in transporting the chosen square diagonal matter above the first stage.

```sh
cd conway-99/experiments
uv run --no-project --with numpy --with scipy python -B square_lifts.py --depth 6 1 2 3 4 5 6 7 8
uv run --no-project --with numpy --with scipy python -B - <<'PY'
from sister_graphs import build
from square_surfaces import Complex, binary_rank
for index in range(1, 9):
    g = Complex(build(index)[0])
    r = binary_rank(g.turning())
    print(index, r, (12848-r)//2, len(g.edges)-g.v+1-binary_rank(g.boundary()))
PY
```

These computations are outside Lean. The [projected period proposal](period_pencil.md) has a narrower first question and is my preferred next step.

## Row sums over arbitrary coefficients

The signed system already forces zero row sums over any abelian coefficient group. This argument is on paper. Put $z=X\mathbf1$. The sum of all row sums is zero since each square carries two opposite signs. The unordered sum of $X_{uv}$ over distinct pairs in $N(i)$ is $-z_i$. Nonadjacent pairs there are in bijection with the nonneighbors of $i$ by completing the square. In particular $(AXA)_{ii}=-2z_i$. Since $AX$ has zero diagonal, the unordered sum of the entries of $AX+XA$ over the same pairs is
```math
 (A^2XA)_{ii}=2z_i+2(Az)_i .
```
Summing the equations gives $(I+2A)z=0$, while the ordinary row sums give $(15I+A)z=0$. Hence $29z=0$. Squaring the first operator gives $(49I+8J)z=0$, so $49z=0$ as well. The two integers are coprime. Adding row equations cannot remove any of the spurious binary solutions.

For the edge kernel, let $w$ send a binary face chain to its vertex incidences and write $\delta$ for the vertex coboundary on edges. Suppose a primitive integral edge solution reduces to a coboundary $\delta a$ modulo two. Write $b_{ij}=a_i+a_j+2c_{ij}$ with the vertex bits lifted to integers. The unsigned face equations imply $\partial^t c=w^t a$ modulo two, so $a$ annihilates $w(\ker\partial)$. In particular, if this image has dimension 98 and $\beta_1=0$, the rational edge kernel vanishes. More generally
```math
 k\le \beta_1+98-\dim w(\ker\partial).
```
Indeed the integral kernel is saturated, so its reduction retains dimension $k$. Its image in binary cohomology has dimension at most $\beta_1$ and the remaining coboundaries lose the one constant vertex direction. The all-ones vector annihilates $w(\ker\partial)$ because summing all edge boundaries shows that a closed chain uses an even number of triangles. Even $k=0$ would still require three period directions to reach 301.
