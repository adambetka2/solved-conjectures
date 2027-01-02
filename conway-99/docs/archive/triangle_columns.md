# Triangle columns

## What the comparison can decide

**Unchecked paper calculations, 30 December 2026.** The following are proposed deductions, with no Lean verification of the new steps. The [locked problem](../../lean/Conway99/MathlibStatement.lean) is [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), including graphs with trivial automorphism group. These tests concern the [column method](column_cycles.md). They do not use automorphisms, integration of periods or a list of graphs.

For a finite simple strongly regular graph with parameters $(v,d,1,2)$ work over $\mathbb Q$. Let $M$ be the symmetric matrices $Y$ supported on distinct nonedges with opposite signs on square diagonals and $AY+YA+Y=0$. Let $R$ be the span of triangle rotations, and put $m=\dim M$. For any triangle $T$ set

$$
Q_T=\mathop{\mathrm{image}}\bigl(\{Y\in M:Y e_x=0\text{ for all }x\in T\}\longrightarrow M/R\bigr),
\qquad c_T=\dim(M/R)-\dim Q_T.
$$

Two candidate statements have different quantifiers.

* For $(243,22,1,2)$, **every** triangle should satisfy $\dim Q_T\ge60$.
* For $(99,14,1,2)$, **some** triangle should satisfy $\dim Q_T\ge1$. The argument below permits other triangles to have $Q_T=0$.

The second claim would test a proposed proof of rigidity at every triangle. Finding one special triangle with a small kernel is a separate question. A witness in $Q_T$ may depend on $T$. The 99-vertex [observation_identity](../../lean/Conway99/ObservationBudget.lean) applies to any linear reading. It does not evaluate these ranks for individual triangles.

## How much information three columns carry

Read the columns at $x,y,z$ in that order. At each step restrict both $M$ and $R$ to the kernels of the earlier readings. Rank-nullity makes $c_T$ the sum of the three differences of reading ranks on these restricted spaces. If a column vanishes, the whole block on its closed neighborhood vanishes by the opposite-diagonal rule. The available sites for the next column therefore number

$$
v-d-1,\qquad v-2d+1,\qquad v-3d+3.
$$

The rank on $M$ at each step is at most the site count minus one. The column sum is zero since $(A+(d+1)I)Y\mathbf1=0$.

For a cyclic skew weight $W$ on a triangle, $AW-WA$ is a rotation. It is symmetric and vanishes on edges and the diagonal by the unique triangle rule. The opposite-diagonal equation follows by reversing the four side weights. The mixed equation follows from $A^2+A=(d-2)I+2J$ and $W\mathbf1=0$.

For the current root $u$, use as labels the vertices $i$ adjacent to $u$ outside the earlier closed neighborhoods. Pair two available sites $a,b$ if $iab$ is a triangle for such an $i$. Its rotation fixes earlier columns and contributes $\pm(e_a-e_b)$ now. Each site has at most two labels. The resulting graph is simple and triangle-free since the label of an edge is its unique common neighbor, outside the sites. Paths give one independent difference per edge, cycles lose one and have length at least four. Thus $s$ incidences give rank at least $3s/8$.

At the first step each site has two incidences. At the second there are $d-2$ labels. For each label delete from its neighborhood the pairs in the local matching meeting the two common neighbors of that label and the first root. At least $d-4$ sites remain paired. At the third step there are again $d-2$ labels. The two sets of common neighbors with the earlier roots share the current root, so deleting at most three pairs leaves at least $d-6$ sites paired.

| Parameters | Sites | Rank caps on $M$ | Incidence floors | Rank floors on $R$ | Cap on $c_T$ |
| --- | --- | --- | --- | --- | --- |
| $(243,22,1,2)$ | 220, 200, 180 | 219, 199, 179 | 440, 360, 320 | 165, 135, 120 | 177 |
| $(99,14,1,2)$ | 84, 72, 60 | 83, 71, 59 | 168, 120, 96 | 63, 45, 36 | 69 |

In particular the proposed pointwise estimate at 99 is $\dim Q_T\ge m-300$, as there are 231 triangles. A lower bound $m\ge301$ would already force a nonzero class at every triangle.

## Why the comparison at 243 should be uniform

Here the rotation span has dimension at most $2673/3=891$. It suffices to get $m\ge1128$. The [existing dimension argument](square_correspondence.md#orthogonality) adapts as follows. On symmetric matrices write $L(Y)=AY+YA+Y$, let $Z$ be the space supported on the diagonal and edges, $k=\dim(Z\cap\ker L)$ and $D$ the space of square signs before imposing $L(Y)=0$.

The two nonconstant eigenvalues $4,-5$ have multiplicities 132 and 110, so $\ker L$ has dimension $132\cdot110$. There are $243\cdot220/4=13365$ independent signs. The spaces $D+\ker L$ and $L(Z)+\mathbb QJ$ are orthogonal. Indeed $L(D)$ vanishes on the diagonal and edges by cancellation across each square, and each sign has total sum zero. Also $J\notin L(Z)$, since $L(X)=J$ would give $X-J/45\in\ker L$, orthogonal to $I,A,J$, whereas $X\in Z$ requires $\langle X,J-I-A\rangle=0$. Hence

$$
m+k\ge13365+132\cdot110+2916+1-29646=1156.
$$

On the 2673 unordered edges let $H$ join opposite sides of a square. Each edge has 20 neighbors. An edge-kernel matrix has zero row sums, then zero diagonal by the diagonal equation. On edges the weights sum to zero around triangles and on nonedges its four side weights sum to zero. Summing the latter equation over the 20 squares at an edge gives $Hw=-19w$ for its weight vector, as in [the edge argument](square_correspondence.md#the-edge-kernel).

Put $U=H^2-20I$. Its entries are between 0 and 4 and its row sums are 380. To check the entry bound, orient the initial edge $xy$. A path of length two uniquely aligns the middle edge $ab$ and the final edge $uv$ so that $x\sim a\sim u$ and $y\sim b\sim v$. If $x=u$, then $y=v$ by uniqueness of the other common neighbor of $x,b$ and this is a return. Otherwise there are at most two choices of $a$ for each of the two final orientations, and $b$ is determined as the common neighbor of $a,y$ other than $x$.

Consequently $U-4H$ acts by $341+76=417$ on these weights. Since $U,H$ are entrywise nonnegative,

$$
417^2 k\le\|U-4H\|_F^2\le2673(4\cdot380+16\cdot20)
=4918320<29\cdot417^2 .
$$

This gives the proposed $k\le28$ and $\dim Q_T\ge1156-28-891-177=60$ for every $T$. The argument would apply to any graph with these parameters, including all [eight examples](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex).

## A mean bound at 99

At a root $x$, label the 84 sites by their pairs of common neighbors with $x$. These are exactly the unordered nonmate pairs of labels among the seven matched pairs in $N(x)$. The first pairing graph is a union of cycles. Write $c_x$ for the number of cycles and $c_{x|T}$ for the number avoiding the two labels of $T$ other than $x$.

At the second and third readings only edges and sites of this full pairing graph have been deleted. A surviving cycle uses neither excluded label because the allowed labels lie outside $T$. Conversely each site of a cycle avoiding those labels has no earlier neighbor, and the links all survive. There are at least 60 and 48 edges respectively. Thus the last two rank losses are at most $11+c_{y|T}$ and $11+c_{z|T}$.

Let each label $i$ have vector $v_i=\pm e_j$ in $\mathbb Q^7$, with opposite signs on matched pair $j$. For a cycle $C$ of length $\ell_C$, let $s_C$ be the sum of the label vectors on its links. Write $r_x$ for the dimension of their span. Modulo the link differences the column is recorded by its cycle sums. The seven rotations through $x$ give on a site with labels $i,i'$ the linear form with coefficient vector $v_i+v_{i'}$, choosing the cyclic orientations appropriately. Hence the cycle rows are $2s_C$. The first rank loss is at most $c_x-1-r_x$.

Average over ordered triangles. Given a root, a cycle meeting $j_C$ matched pairs avoids the excluded pair in $7-j_C$ of seven choices. Consequently

$$
\mathbb E_T c_T\le21+\mathbb E_x\left[\sum_C(3-2j_C/7)-r_x\right].
$$

Cauchy–Schwarz on the successive link labels of each cycle, followed by summation over all nonmate pairs, gives

$$
\sum_C\frac4{\ell_C}s_Cs_C^\top
\preceq\sum_{\{i,i'\}\text{ nonmates}}(v_i+v_{i'})(v_i+v_{i'})^\top=24I .
$$

Taking the trace on their span gives $`r_x\ge\sum_C\|s_C\|^2/(6\ell_C)`$. Check the cost $`3-2j_C/7-\|s_C\|^2/(6\ell_C)`$ against $71\ell_C/168$.

* On a four-cycle all four labels are distinct. A repeat at distance two repeats a site. With four distinct axes the cost is $13/7-1/6=71/42$. With exactly one matched pair the root, labels and sites induce 17 edges. The two unpaired labels have degree three and share the degree-four root, excluded by [missing_edge](../../lean/Conway99/NineMoments.lean). Two matched pairs give a grid, at cost $17/7$, exceeding the allowance by $31/42$.
* A five-cycle uses at least three axes since two axes give only four sites. Its odd length gives $`\|s_C\|^2\ge1`$, so $15/7-1/30\le5\cdot71/168$.
* For $\ell_C\ge6$ two axes already give the estimate $17/7\le6\cdot71/168$.

Each grid cycle at a root uses a whole grid through it, and that grid determines the cycle. Thus the average number of grid cycles is at most $9g/99=g/11$ for $g$ grids. The proposed estimate becomes

$$
\mathbb E_T c_T\le21+84\cdot71/168+31g/462=56.5+31g/462.
$$

By [period_rank](../../lean/Conway99/BalancedPeriods.lean), [grid_period](../../lean/Conway99/GridPeriods.lean) and [edge_ten](../../lean/Conway99/EdgeGap.lean), $m-231\ge56+\max(1,g)$. Subtracting the upper estimate on the mean gives

$$
\mathbb E_T\dim Q_T\ge\max(1,g)-\tfrac12-31g/462\ge100/231 .
$$

If all steps check out, the sum of the 231 kernel dimensions is at least 100 and some triangle has a nonzero class. The same class can occur for multiple triangles. This calculation gives no injectivity conclusion at any chosen triangle.
