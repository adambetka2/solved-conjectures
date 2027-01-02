# The 39-vertex test

[OuterTest.lean](../lean/Conway99/OuterTest.lean) proves the nullity estimate in [O2–O3](derivations/fringe_equations.md#testing-the-equations-on-39-vertices). It applies over $\mathbb Q$ to every [graph in the question](../lean/Conway99/MathlibStatement.lean), every triangle and every qualifying choice of evaluations. [LineLoss.lean](../lean/Conway99/LineLoss.lean) strengthens this to $m\le h\le m+12$ and $289\le h\le735$ for every such test. The [numerical bounds on $`m`$](../PROOF.md#current-bounds) remain unchanged.

## Equations and choices

Let $D$ be the space of signed square assignments, $Y=LX=AX+XA+X$ and $m=\dim(D\cap\ker L)$. Fix a triangle $T$. Its 36 neighbors form the fringe $U$. Put $O=V\setminus(T\cup U)$ and $f=\dim\mathop{\mathrm{fringeConstants}}(G,T)$, the dimension of centered functions constant on each fringe component. This is $c-1$ in the paper. Lean uses $f$ throughout.

1. Set the 39 columns of $Y$ on $T\cup U$ to zero.
2. Select 18 vertices $E\subseteq O$ whose evaluations separate the $3$-eigenvectors supported on $O$. Set $((A+4I)Y)_{ij}=0$ for distinct $i,j\in E$. The block is symmetric with zero diagonal after step 1. `outer_pair_kernel` verifies that one equation per unordered pair suffices.
3. Select $F\subseteq O$ of size $f$ with independent evaluations on the $-4$-eigenvectors supported on $O$. Set the columns of $Y$ on $F$ to zero. Overlap with $E$ is allowed.

`outer_samples_exist` supplies these choices for every triangle. `outer_test_size` counts 39 initial columns, 153 unordered pairs and at most five further columns. Write $h$ for the dimension left after all three steps.

## What the tests miss

For $S\subseteq O$ let $R(S)$ consist of symmetric matrices vanishing on the diagonal and edges whose columns are $-4$-eigenvectors supported on $S$. With $S=O\setminus F$, `outer_test_exact` and `outer_test_excess` give
```math
 \mathop{\mathrm{outerTest}}(G,T,E,F)=D\cap L^{-1}R(S),\qquad
 h=m+\dim(L(D)\cap R(S)).
```
Thus changing the separating set $E$ cannot change the kernel. A matrix in $R(S)$ contributes to the error only if it has a signed square lift.

[negative_column_bound](../lean/Conway99/NegativeColumns.lean) bounds the dimension of symmetric matrices zero on the diagonal and edges with columns in any $d$-dimensional subspace of the $-4$ eigenspace by $\binom{d-2}{2}$. The rational proof uses connectivity of the active vertices to find a column costing at most $d-3$ dimensions in every nonzero such space. Killing this column lowers the available column dimension by at least one.

For $s$ independent negative evaluations, `outer_test_general` gives $m\le h_s\le m+\binom{8+f-s-2}{2}$ with truncated natural subtraction. At $s=f$, eight dimensions remain for the columns. The following are upper bounds on the excess nullity over $m$.

| Equations imposed | Excess at most | Lean declaration |
|---|---:|---|
| Step 1 | 200 | `line_bare` |
| Steps 1 and 2 | 47 | `line_no_extra` |
| Steps 1 through 3 | 12 | `line_test_bound` |
| All three steps and $n=1,2,3,4,5$ suitably chosen further columns | 8, 5, 2, 1, 0 respectively | `line_steps`, `outer_test_steps` |

Each $n$ has its own choice of $n$ additional columns. At $n=5$, `outer_test_completion` gives equality of the solution spaces. Alternatively, `line_samples` recovers the full space using at most 12 individual entries of $Y$ at nonedges in $S$. The entries selected in the proof detect all of $R(S)$ and can be chosen independently of $X$. Starting from step 1 alone, `outer_bare_completion` together with `line_bare` selects exactly $h_0^{\rm bare}-m\le200$ nonedge entries of $Y$ inside $O$, where $h_0^{\rm bare}$ is the nullity after step 1.

### Why the eighth dimension costs less

Let $H$ be any rational $d$-dimensional subspace of the $-4$ eigenspace supported in $O$. Let $R_H$ consist of symmetric matrices with columns in $H$, zero on the diagonal and on edges. The [column estimate](../lean/Conway99/OuterLoss.lean) `frame_column_bound` gives
```math
 \dim R_H+(d-7)_+\le \binom{(d-2)_+}{2}.
```

The saving comes from `frame_obstruction`. For $d\ge8$ there is an active vertex where restriction of $H$ to the closed neighborhood has rank at least four. A column here costs at most $d-4$, since it vanishes on that neighborhood. Killing it leaves every column in the hyperplane of $H$ vanishing at that vertex by symmetry. Iterate to dimension seven and use `negative_column_bound`.

Here is the obstruction. Let $P$ be the orthogonal projector onto $H$, $a_i=P_{ii}$, $I$ the set where $a_i>0$, $k_i=|N(i)\cap I|$, and $w_i$ row $i$ of $A+\frac12\mathrm{Id}$. Write
```math
 W_i=\sum_{j,k}w_{ij}w_{ik}P_{jk}^2,\qquad
 \sum_iW_i=\frac{49}4\sum_i a_i^2+2d .
```
The identity uses $(A+\frac12\mathrm{Id})^2=\frac{49}4\mathrm{Id}+2J$ and $P^2=P$. At inactive vertices at most ten neighbors are active. Their evaluation vectors sum to zero. Cauchy's inequality on the other nine positions gives $W_i\ge\frac{10}9\sum_{j\sim i}a_j^2$.

Suppose every active restriction has rank at most three. Set $t=7/4-(8-k_i)/7$ and $B=P\mathop{\mathrm{diag}}(w_i-te_i)P$. Then $\mathop{\mathrm{tr}}(B^2)\ge\frac35\mathop{\mathrm{tr}}(B)-\frac{27}{100}$ by completing the square on a space of dimension at most three. Use $16a_i^2\le k_i\sum_{j\sim i}P_{ji}^2$ from $AP=-4P$. The [scalar inequality](../lean/Conway99/OuterFrame.lean) `frame_scalar` and [local estimates](../lean/Conway99/OuterEnergy.lean) give
```math
 \frac{49}4a_i^2+\frac{161}{40}a_i
 <W_i+\frac35\left(k_i a_i-\sum_{j\sim i}a_j\right)
 +\frac{10}9(14-k_i)a_i^2+\frac{27}{100}+\frac{27}{800}(8-k_i).
```
Sum over $I$. The linear neighbor terms cancel. The inactive vertices pay for the term with $14-k_i$, and $\sum_{i\in I}(8-k_i)\le8(60-|I|)$ counts edges to $O\setminus I$. As $\sum_i a_i=d$, the total identity forces $\frac{81}{40}d<\frac{81}5$, contradicting $d\ge8$.

### Why the fifth and seventh dimensions also save one each

The [line argument](negative_lines.md) uses all the $-4$ modes supported on $S$. At $d=5$, three independent remainders would give a family of quadratic forms on the evaluations. The lines spanned by independent adjacent evaluations would have to form a graph with ten vertices of degree three and no triangles or quadrangles. Projection from the point shared by any two adjacent lines would make the eight remaining vertices bipartite with ten edges. Such a graph must contain a quadrangle. [`branch_five`](../lean/Conway99/BranchLoss.lean) therefore gives $\dim R(S)\le2$ for every such support.

At $d=7$ on the exterior, [`line_seven`](../lean/Conway99/LineLoss.lean) rules out nine independent remainders. The same kind of line graph would have to contain a pentagon or a hexagon. In either case the common zeros of the restricted forms force too few possible incidences outside the cycle.

Killing an active column preserves the full supported mode space on the smaller support. For $S\subseteq O$ and $d\ge5$, `line_saving` combines these estimates to give
```math
 \dim R(S)+\max(1,d-5)\le\binom{d-2}{2}.
```
At dimensions $5,6,7,8$ the successive upper bounds are $2,5,8,12$. Both line arguments require the full supported mode space. The estimate for an arbitrary subspace in `frame_column_bound` remains separate.

## The remaining inequalities

`line_limits` gives $289\le h\le735$ using the existing bounds on $m$. Let $b'$ be the rank of the three steps on $D$. By `outer_test_rank`, $b'+h=2079$. `line_transfer` gives $b'\ge1344$. The following goals require one qualifying choice per graph. The first strict improvement on $m\le723$ via $m\le h$ requires $h\le722$, or $b'\ge1357$.

| Open premise on $h$ | Equivalent premise on $b'$ | Consequence |
|---|---|---|
| $h\le600$ | $1479\le b'$ | $m\le600$ |
| $462\le h\le550$ | $1529\le b'\le1617$ | $450\le m\le550$ |

The error estimate alone gives neither premise. Even exact completion leaves the dimension of the resulting kernel to be bounded.

For the other estimate in O3, let $a'$ be the rank of reading the 36 fringe columns of **$`X`$** on the partial kernel. At $s=f$, `outer_test_fringe` and $a'\le h\le m+12$ give $a'-12\le m\le a'+\dim M^o\le a'+45$ using [outer_gram_bound](../lean/Conway99/OuterGram.lean). Here $M^o$ consists of full solutions supported on $O\times O$. Replacing 45 by $16+3c$ requires the [sharper support estimate](derivations/outer_support.md#matrices-supported-outside-a-triangle), still on paper.

There is a second reduction at a single vertex $x$. Write $d_x$ for the dimension of the mixed matrices in `extendedSquares` vanishing on all columns of $N[x]$. The [last pair of neighbors](../lean/Conway99/NeighborModeLast.lean) gives $m\le643+d_x$ for every $x$ by `neighborMode_exterior` and `neighborMode_exterior_iff`. Thus $h\le655+d_x$. An estimate $d_x\le79$ at one vertex would improve the ceiling for $m$ to 722. This estimate is open.

## A paper test for the upper bound

The [exterior square count](exterior_squares.md#the-census) and the [commuting column calculation](fringe_rank.md#a-bound-from-the-commuting-space) give two ways to test the **same** $h$ as above. See the [formalized bounds](#formalized-bounds-on-the-commuting-space) for the precise scope of the Lean results. In particular the two implications about exterior edge weights below are open. The estimates use no symmetry of the graph.

### Which remainders lift

Put $W=T\cup U$, $R=R(O\setminus F)$ and $r=\dim R\le12$. Use the entrywise inner product on symmetric matrices. Let $C$ be the symmetric matrices commuting with $A$, zero on the diagonal and edges, **equal** on opposite square diagonals. Write $C_0$ for the centered part. Define
```math
 C_R=C_0\cap R^\perp .
```
Then
```math
 \boxed{L(D)\cap R=R\cap C_0^\perp,\qquad h+66=r+\dim C_R.} \tag{1}
```
This lets us impose the equations against $R$ on the commuting side before bounding any columns. If $R$ is large, counting its dimension without those equations can overcharge the error.

**Proof.** Write $N$ for the symmetric matrices supported on the diagonal and edges, and $`M_*=\ker L`$ on all symmetric matrices. The [dual description](../lean/Conway99/BalancedDual.lean) gives $`C=(D+N+M_*)^\perp`$. Also $C=C_0\oplus\langle J-I-A\rangle$ since $A$ has simple top eigenvalue. Every $Y\in R$ is orthogonal to the last summand and $LY=-7Y$.

If $Y=LX$ with $X\in D$, then $`Y+7X\in M_*`$, giving the forward inclusion. Conversely, for $Y\in R\cap C_0^\perp$ write $Y=X+K+H$ with $X\in D$, $K\in N$ and $`H\in M_*`$. Then $LK=-7Y-LX$ vanishes on the diagonal and edges by square cancellation. On a nonedge $LK$ is the sum of the four side weights of its square. Thus $LK\in C$ by [shift_dual](../lean/Conway99/BalancedMargins.lean).

Here the close term can always be removed. The image of $`(D+N)\cap M_*`$ under the projection $D+N\to N$ lies in $`\{K\in N:LK\in C\}`$ by the same cancellation. Its kernel has dimension $m$. Its domain has dimension $297+\dim C=m+364$ by [dual_dimension](../lean/Conway99/BalancedDual.lean) and [dual_square_identity](../lean/Conway99/BalancedMargins.lean). The target has dimension 364 by `thin_rank`. Thus there exists $X'\in D$ with $`X'+K\in M_*`$. It follows that $-7Y=L(X-X')$, proving the reverse inclusion.

The pairing of $R$ with $C_0$ has the same rank on both sides. Its left kernel has dimension $h-m$ by the first inclusion and its converse. Its right kernel is $C_R$. Use $\dim C_0=m+66$ from [centered_dual_rank](../lean/Conway99/BalancedPeriods.lean) to obtain (1). $\square$

### The smaller system

For $S\subseteq U$, let $J_R(S)$ consist of $B\in C_R$ with $B_{WW}=0$ and $Be_s=0$ for $s\in S$. In square coordinates leave one common weight per square with neither diagonal wholly in $W$ and no vertex in $S$. Extend by zero on all other squares. The remaining equations are zero row sums, $AB=BA$ and orthogonality to $R$. In particular these equations involve no unknown signed lift.

Let $j,\kappa$ count triangles and squares in $U$. For $u\in U$ let $\tau_u$ indicate membership in a triangle in $U$, $\kappa_u$ count the squares in $U$ through $u$, and $P_u=N(u)\cap O$. For a subset $S$ write $\kappa_{\rm away}(S)$ for the squares in $U$ avoiding $S$. The initial number of free square weights is
```math
 (396+6j+4\kappa)+(900-9j-4\kappa)+(171+3j+\kappa)=1467+\kappa.
```
The three terms have respectively two, three and four vertices in $O$. This uses the [census](exterior_squares.md#the-census). These are counts of coordinates before the linear equations.

**One column.** The block $B_{WW}$ costs at most $540-\kappa$ dimensions by [the principal block estimate](fringe_rank.md#a-bound-from-the-commuting-space). Briefly the three columns on $T$ cost at most 213, and after killing them the three cross-wing blocks cost at most 109 each. The $\kappa$ square equalities are independent modulo their margin equations. The same calculation applies to $C_R\subseteq C_0$.

Once the block vanishes, column $u$ has $60-10=50$ possible entries. A further $3-\tau_u-\kappa_u$ vanish by the nonadjacent pairs among the three neighbors of $u$ in $U$ whose second common neighbor is outside $W$. These zeros are distinct by the two-common-neighbor rule. The column sum saves one more dimension, leaving cost at most $46+\tau_u+\kappa_u$. This is [the one-column count](fringe_rank.md#testing-one-additional-column). Thus
```math
 h\le520+r+\tau_u-\kappa_{\rm away}(\{u\})+\dim J_R(\{u\}). \tag{2}
```

**Two columns.** Take $v$ adjacent to $u$ in a different wing. Put $\tau=\tau_u=\tau_v$ since either $uv$ completes in $U$ or both vertices have their cross edges completed outside $U$. Let $\kappa_{uv}$ count the squares in $U$ on that edge. Exactly
```math
 7+2\tau+\kappa_{uv}
```
free squares involve both columns. Indeed among the ten vertices of $P_u$, exactly $1-\tau$ are adjacent to $v$. Each of the remaining $9+\tau$ gives a square on $uv$. It fails to be free precisely when the other common neighbor of $v$ and this vertex lies in $U$. The two neighbors of $v$ in $U$ other than $u$ account for $2-\tau-\kappa_{uv}$ such failures. The adjacent pair with $u$ accounts for $\tau$ and a second common neighbor in $U$ accounts for each of the $\kappa_{uv}$. Subtracting proves the count.

After the first column vanishes, subtract those shared coordinates before using the sum on the second column. The combined cost is at most
```math
 2(46+\tau)+\kappa_u+\kappa_v-(7+2\tau+\kappa_{uv})
 =85+\kappa-\kappa_{\rm away}(\{u,v\}).
```
The two sums can be used successively because each column has private coordinates. Equivalently, pinning the two columns deletes $`87+\kappa-\kappa_{\rm away}(\{u,v\})`$ square variables, leaving $`1380+\kappa_{\rm away}(\{u,v\})`$. Consequently
```math
 h\le559+r-\kappa_{\rm away}(\{u,v\})+\dim J_R(\{u,v\}). \tag{3}
```

### What the remaining solutions must do

Use the [exterior edge space](fringe_rank.md#the-contribution-from-exterior-triangle-edges) $\mathcal K$. Its elements $K$ are symmetric weights only on edges of triangles wholly in $O$, with zero vertex sums and zero sum on each triangle. Their shifts $LK$ vanish on $W\times W$ and belong to $C_R$. Indeed they are centered, commute with $A$ by $A^2+A=12I+2J$, and give the perimeter sums on squares. Their orthogonality to $R$ follows from $\langle LK,Y\rangle=-7\langle K,Y\rangle=0$. Define
```math
 b_S=\dim\{K\in\mathcal K: K\mathbf1_{P_s}=0\ \ (s\in S)\},\qquad
 e_S=\dim\big(J_R(S)/(J_R(S)\cap L\mathcal K)\big).
```
The intersection has dimension at most $b_S$ since $(LK)e_s=K\mathbf1_{P_s}$.

For **each** triangle there is a $u\in U$ satisfying $`b_{\{u\}}+\tau_u\le11`$. This choice involves only the exterior triangles and their contacts. In fact (F9) in the linked paper calculation gives, with $b=\dim\mathcal K$,
```math
 \frac1{36}\sum_{u\in U}(b_{\{u\}}+\tau_u)
 \le\frac{20b}{27}+\frac j{12}<12 .
```
For the strict inequality use $b\le16$ if $j=0$, $b\le15$ if $1\le j\le4$, and $b\le24-2j$ if $5\le j\le12$. This argument for the choice of column has no connectedness hypothesis.

Choose any such $u$ and either cross neighbor $v$. Since $`b_{\{u,v\}}\le b_{\{u\}}`$, (2) and (3) give
```math
 \boxed{h\le531+r+e_{\{u\}},\qquad h\le570+r+e_{\{u,v\}}.} \tag{4}
```
With $r\le12$, the respective constants are 543 and 582. The following two conditions each suffice at **one** qualifying choice in every graph.

| Zeros in addition to the defining equations of $J_R(S)$ | Open implication for all such $B$ | Conclusion |
|---|---|---|
| $`S=\{u\}`$. Zero weights on the exterior squares containing a chosen outer edge with at most three such squares. | $B=LK$ for some $K\in\mathcal K$ | $h\le546$ |
| $`S=\{u,v\}`$. Zero weights on the exterior squares containing a chosen outer vertex lying on at most twelve such squares. | $B=LK$ for some $K\in\mathcal K$ | $h\le594$ |

To check the first choice, the census gives $4\kappa+3j\le108$ and $j\le12$, so $q=171+3j+\kappa\le225$. The mean number of exterior squares per outer edge is $4q/240<4$. For the second, if $j<12$ choose the outer tip $x$ of a cross edge completed outside $U$. At least one pair of its six fringe contacts is adjacent, so the [single-column count](derivations/outer_support.md#a-restriction-on-the-support-of-a-single-column) gives at most $15-3=12$ exterior squares through $x$. If $j=12$, take any outer vertex and allow up to 15 squares. In that case $b=0$ and (3) gives the stronger $h\le586$ under the corresponding implication.

Indeed if $a$ scalar readings have kernel contained in $L\mathcal K$ on $J_R(S)$, then $e_S\le a$. This uses the kernel of the readings and does not assume they vanish on $L\mathcal K$. Thus (4) proves the table. Equivalently, if $h\ge547$, then for **every** qualifying $u$ and every such edge there is a solution with the stated zeros that is not an exterior shift. The corresponding obstruction at $h\ge595$ holds at every qualifying pair and vertex for $j<12$.

### A weaker local condition for 600

There is also a test requiring equality with an exterior shift **only on $`U\times O`$**. It uses the [paper estimate for commuting matrices](derivations/outer_support.md#matrices-supported-outside-a-triangle) $\dim C^o\le17+3c$, where $C^o$ consists of members of $C_0$ supported on $O\times O$ and $c$ is the number of fringe components.

Fix the same $u$. Pick $o\in P_u$ adjacent to none of the three neighbors of $u$ in $U$. This is possible since the mate edge completes on $T$ and the two other edges exclude at most two of the ten choices. On $`J_R(\{u\})`$ prescribe $B_{U,o}=0$. This costs at most 24 dimensions. Six entries already vanish on edges. Another three vanish since $Be_u=0$ kills the principal block on $N[u]$ by the square rule. The sums in the three wings vanish separately since $B$ kills $T$ and commutes with $A$. Each wing has nine available entries before using its sum.

**Sufficient condition.** Suppose every remaining $B$ agrees on $U\times O$ with $LK$ for some $K\in\mathcal K$. Then $h\le593$.

In fact the image of this block costs at most $`b_{\{u\}}`$, and its kernel lies in $C^o$. By (2),
```math
 h\le 543+24+17+3c-\kappa_{\rm away}(\{u\})
 =584+3c-\kappa_{\rm away}(\{u\}).
```
For $c\le3$ this is at most 593. Each component has the same even number of vertices in each wing by the matchings. Thus for $c\ge4$ there are at least $2c-6$ components of size six. A cubic component on six vertices is a prism. If triangle-free it would be $K_{3,3}$, impossible by the common-neighbor count. Otherwise the three vertices off a triangle have exactly one contact each with it and must form a triangle themselves. Each such prism contributes three squares, and at most one of the prisms contains $u$. So $`\kappa_{\rm away}(\{u\})\ge3(2c-7)`$, which suffices.

The condition can be checked column by column. Let $D_p=N(p)\cap U$ and let $H_z$ consist of the neighbors of $z\in O$ on triangles wholly in $O$. At $z$ one must have
```math
 B_{U,z}=\sum_{p\in H_z} k_{pz}\mathbf1_{D_p}. \tag{5}
```
The coefficients, if they exist, are unique. In a dependence their sum vanishes since each $D_p$ has size six. Two such sets meet in at most one point since the vertices already share $z$. Summing the equations over the six contacts of a coefficient of maximum absolute value forces total weight of the opposite sign at least six times that maximum. Zero sum would require at least twelve coefficients, whereas $|H_z|\le8$. This proves independence. The coefficients automatically sum to zero at $z$ by the wing sums. They must still agree from both ends of each edge and sum to zero on each exterior triangle. These checks together with (5) are equivalent to the required block agreement. They do not involve $B_{OO}$.

### How much local consistency is needed

One can bound the cost of the consistency checks without solving for the exterior block. The following test uses matrices with 36 rows and at most **22 columns**, constructed from the graph alone. It leaves the incidence condition (5) as a separate question.

Let $G=A_{UO}$ in this calculation, $G_p$ its column at $p$, $D_U=A_{UU}$ and $C_O=A_{OO}$. Put $`L_z=\{w:z,w\text{ are opposite in an exterior square}\}`$ and write $d_z$ for the number of edges among the six fringe neighbors of $z$. Then $|H_z|=2+2d_z$, $|L_z|\le15-3d_z$ and $0\le d_z\le3$.

Define two local numbers at each $z$.

* $\alpha_z$ is the dimension of the space of $t\in\mathbb Q^{H_z}$ such that
```math
 \sum_{p\in H_z} t_p\big((GC_O)_p-2G_z\big)
       \in\mathop{\mathrm{span}}\{G_w:w\in L_z\cup H_z\}.
```
  This uses $|L_z|+2|H_z|\le19+d_z\le22$ columns. In particular $\alpha_z$ measures only the possible $t$, with no charge for a nonunique expression on the right.
* $\beta_z$ is the nullity of the columns $G_w$ for $w\in L_z$ together with $G_p+G_q$ for each exterior triangle $zpq$. This uses at most $16-2d_z$ columns.

On $`J_R(\{u\})`$ let $a$ be the dimension of the joint image of the columns $B_{U,z}$ modulo the respective spans in (5). For every choice of $u$ satisfying $`b_{\{u\}}+\tau_u\le11`$,
```math
 \boxed{h\le531+r+a+
    \left\lfloor\tfrac12\sum_z\alpha_z\right\rfloor+
    \left\lfloor\tfrac13\sum_z\beta_z\right\rfloor.} \tag{6}
```
In particular, if (5) holds on this space and $3\sum\alpha_z+2\sum\beta_z\le41$, then $h\le549$. The threshold 341 gives $h\le599$. If (5) can only be shown after the 24-dimensional prescription above, the threshold 197 still gives $h\le599$. No bound on those sums is presumed.

**Proof.** Pay $a$ dimensions to impose (5). Write $Y=B_{UO}$ and $Z=B_{OO}$. By uniqueness in (5) there is a linear choice of $K$ on $O$ with $Y=GK$, $K_{pz}=0$ unless $p\in H_z$, and zero column sums. Symmetry of $K$ is not assumed. Put
```math
 \Delta=K-K^t,\qquad Q=Z-C_OK^t-KC_O-K .
```
The equations $D_UY+GZ=YC_O$ and $D_UG+GC_O=2J-G$ imply
```math
 GQ=GC_O\Delta,\qquad Q_{zz}=2\sum_p\Delta_{pz}. \tag{7}
```
For the diagonal use $Z_{zz}=K_{zz}=0$ and the zero column sums.

Off the diagonal, column $z$ of $Q$ is supported on $L_z\cup H_z$. For an edge completed in $U$, there is no common neighbor in $O$ and no weight of $K$ on that edge. For a nonedge with both common neighbors in $U$ all terms vanish by $B_{WW}=0$. If $w,z$ have common neighbors $i\in U,p\in O$, the square rule gives
```math
 Z_{wz}=Y_{ip}=K_{wp}+K_{zp}=(KC_O+C_OK^t)_{wz}.
```
Indeed $w,z$ are the only common neighbors of $i,p$. This accounts for every position outside the indicated support.

By (7), the possible columns of $\Delta$ have dimensions at most $\alpha_z$. Each skew edge coordinate occurs in two columns. Thus the whole image in $\Delta$ has dimension at most $\frac12\sum_z\alpha_z$. To see this, choose a basis of coordinate functionals on that image from unordered edges, choosing a sign once per edge. Each vertex sees an independent subset of the chosen functionals, and counting their incidences gives twice the dimension.

On the kernel $\Delta=0$, the matrix $K$ is symmetric and centered. Now $Q$ is the exterior block of $B-LK$. Its diagonal is zero, its three entries at the sides of each exterior triangle agree, and it has equal entries on the diagonals of each exterior square. The triangle entry is the negative of the sum of the three edge weights of $K$. The square property follows from the perimeter formula. Since $GQ=0$, column $z$ costs at most $\beta_z$. Each triangle coordinate occurs at three vertices and each square coordinate at four. Choosing independent coordinate functionals as before gives image dimension at most $\frac13\sum_z\beta_z$.

When both images vanish, the triangle sums vanish, so $K\in\mathcal K$. Extending it by zero to the whole graph gives $B=LK$ on all blocks. The dimension spent beyond these shifts is therefore bounded by the three costs in (6). Apply (4). $\square$

The implication still needed for (5) can itself be stated using the fringe columns. On the nonedges $wz$ with exactly one common neighbor $i$ in $U$ set $`Z_1(Y)_{wz}=Y_{ip}`$ for the other common neighbor $p$. Set all remaining entries of $Z_1$ to zero. Then, **before** assuming (5), the equations force
```math
 (YC_O-D_UY-GZ_1(Y))_z\in\mathop{\mathrm{span}}\{G_w:w\in L_z\}. \tag{8}
```
Indeed $Z-Z_1(Y)$ uses only exterior squares. The columns of $Y$ have zero sum in each wing and vanish on the six contacts, $YG^t$ is symmetric, and the two entries of $Y$ on opposite diagonals of each two-fringe, two-outer square agree whenever both diagonals cross between the two sets. These are necessary equations involving only $Y$. Showing that they force (5), possibly using consistency between the exterior square entries omitted in (8), would address the term $a$. Merely satisfying (8) does not give a construction of $B$.

### A condition on the rectangular block alone

There is a shorter route to the numerical targets that avoids both (F9) and the support estimate for $C^o$. Define $\mathcal Y(S)$ on the $36\times60$ rectangle over $\mathbb Q$ by the following equations.

1. Set $Y$ to zero on edges and on the rows in $S$. On each square with a $UO$ diagonal, set that entry to zero if the opposite diagonal lies in $W$, and equate the two entries if both diagonals are of type $UO$.
2. Require $Y\mathbf1=0$, zero column sums in each wing and $YG^t=GY^t$.
3. Impose (8) separately at each $z$. Equivalently, test the left side against all vectors annihilating the indicated columns of $G$.

Put $\gamma_z=\dim\ker G_{*,L_z}$ and
```math
 n_S=\dim\mathcal Y(S)+\left\lfloor\tfrac14\sum_{z\in O}\gamma_z\right\rfloor .
```
No exterior weights are variables of this system. Step 1 starts with $1296-3j$ square variables before pinning, by the first two terms of the census above. After pinning one column it leaves at most 1249, and after pinning the adjacent pair at most 1209.

For any $u$ and either cross neighbor $v$,
```math
 \boxed{\begin{aligned}
 h&\le532+\tau_u-\kappa_{\rm away}(\{u\})+n_{\{u\}},\\
 h&\le571-\kappa_{\rm away}(\{u,v\})+n_{\{u,v\}} .
 \end{aligned}} \tag{9}
```
In particular at a vertex outside the fringe triangles, **17** suffices for $h<550$ and **67** for $h<600$ as upper bounds for $`n_{\{u\}}`$. The corresponding two-column test for $h<600$ allows **28**, regardless of $\tau_u$. These sufficient conditions are open. Each only needs to hold once per graph.

**Proof.** The image of $J_R(S)$ on the rectangle satisfies steps 1–3. In the kernel, $Z$ is given by one scalar per exterior square, with $GZ=0$. Its column at $z$ therefore has at most $\gamma_z$ degrees of freedom. Choose independent square readings forming a basis of the dual of the kernel. Each chosen reading is seen at all four vertices of its square, and the readings seen at a vertex are independent. Hence four times the kernel dimension is at most $\sum_z\gamma_z$. This gives $\dim J_R(S)\le n_S$, and (2) and (3) give (9). $\square$

The rectangle also gives an upper bound for $a$ in (6). Take the dimension of the image of $`\mathcal Y(\{u\})`$ modulo the spans in (5).

### Recovering the exact equations

One can retain the consistency between columns if (9) loses too much. Let $\mathcal Q$ be the space of exterior square weights, embedded as symmetric matrices on $O$ equal on the two diagonals, zero elsewhere. For symmetric $Z$ on $O$ set
```math
 \mathcal P(Z)=\left(GZ,\ (x^t Z y)_{x\in\mathcal E,\ y\in\mathcal F},\
                     (\langle Z,R_i\rangle)_i\right),
```
where $\mathcal E,\mathcal F$ are bases of the $3,-4$ eigenspaces supported on $O$ and the $R_i$ are a basis of $R$. Restrict vectors and matrices to $O$ in this display. In $\mathcal Y(S)$ replace step 3 by
```math
 (YC_O-D_UY,0,0)-\mathcal P(Z_1(Y))\in\mathcal P(\mathcal Q). \tag{10}
```
Call the resulting space $\mathcal Y_*(S)$. The image on the right is fixed for all pins and is generated by at most 225 vectors. Then
```math
 \dim J_R(S)=\dim\mathcal Y_*(S)+\dim\ker(\mathcal P|_{\mathcal Q}).
```

**Proof.** The necessity of (10) follows from $Z-Z_1(Y)\in\mathcal Q$ and commutation. Conversely choose a witness in $\mathcal Q$ and add it to $Z_1(Y)$ to obtain $Z$. Assemble $B$ with zero $WW$ block and zero rows and columns on $T$. The square rules, pins and orthogonality hold by construction. The commutator $K=AB-BA$ vanishes outside $O\times O$ by step 2 and the first component of (10). Also $B$ is centered. Indeed multiplying $GZ=YC_O-D_UY$ on the left by $\mathbf1^t$ gives $6\mathbf1^t Z=0$ since $D_U$ is cubic and $Y$ has zero column sums.

Now $AK+KA+K=2[J,B]=0$. Thus the image of $K$ is invariant under $A$ and supported on $O$. Since $K$ is skew and interchanges the $3$ and $-4$ spaces, only their exterior mixed block can survive. For its entries $x^t K y=7x^t Z y=0$ by (10), proving commutation. This proves surjectivity onto $\mathcal Y_*(S)$. At $Y=0$ the possible $Z$ are exactly the kernel displayed above. $\square$

### Which edges can carry different coefficients

Here is a paper reduction without pinning a fringe column. Write $J=J_R(\varnothing)$ and let $a_0$ be the dimension of the image of
```math
 J\longrightarrow\bigoplus_{z\in O}\left(\mathbb Q^U/
    \mathop{\mathrm{span}}\{G_p:p\in H_z\}\right),\qquad B\longmapsto ([B_{U,z}])_{z\in O}.
```
Thus $a_0$ counts independent failures of (5) jointly over all columns. It is also the dimension obtained by taking the same column quotients on the exact rectangular image $\mathcal Y_*(\varnothing)$ in (10). The relaxation $\mathcal Y(\varnothing)$ gives an upper bound.

Let $E_0$ consist of edges on triangles wholly in $O$ which themselves lie on **no square wholly in $`O`$**. Put
```math
 s=\dim\{\Delta\in\mathbb Q^{O\times O}:
      \Delta^t=-\Delta,\ \Delta_{pz}=0\text{ if }\{p,z\}\notin E_0,\ G\Delta G^t=0\}.
```
For each qualifying test the paper estimates below give
```math
 \boxed{h\le548-3j+a_0+s,\qquad s\le42.} \tag{11}
```
In particular $a_0\le132+3j$ suffices for $h\le722$, and $a_0\le10+3j$ for $h\le600$. For $h\le550$ the first inequality asks for $a_0+s\le2+3j$. Each condition needs one qualifying choice per graph. No such bound on $a_0$ has been established.

**Why the edge set shrinks.** On the kernel defining $a_0$, use (5) to write $Y=GK$ with zero column sums for $K$. Put $\Delta=K-K^t$. Symmetry of $YG^t$ gives $G\Delta G^t=0$. Consider an edge $pz$ in an exterior triangle $pzr$. The neighbors of $p$ outside this triangle and those of $z$ outside it are matched by the squares on $pz$. Indeed each neighbor on either side has exactly one other common neighbor with the opposite endpoint. Each list has six vertices of $U$ and six of $O$. Thus the number of $OO$ matches equals the number of $UU$ matches.

If $pz$ lies on an exterior square, choose a $UU$ match $i\in D_p$, $k\in D_z$. The two common neighbors of $i,z$ are $p,k$, and those of $k,p$ are $z,i$. Therefore (5) and the equal-diagonal rule give
```math
 K_{pz}=Y_{iz}=Y_{kp}=K_{zp}.
```
This proves the support restriction edge by edge.

After imposing $\Delta=0$, the possible $K$ cost at most $3(32-j)-60=36-3j$ dimensions. There are $32-j$ exterior triangles, their edges are disjoint, and the unsigned vertex incidence matrix on those edges has independent rows. Indeed a row dependence changes sign on every such edge and every vertex lies on an exterior triangle. No condition on the sum on each triangle is needed.

At $Y=0$ the residual belongs to $C^o\cap R^\perp$. By the [paper estimate for exterior support](derivations/outer_support.md#matrices-supported-outside-a-triangle) it costs at most $17+3c$. The [principal estimate](fringe_rank.md#a-bound-from-the-commuting-space) and (1) now give
```math
 h\le486-\kappa+a_0+s+36-3j+17+3c .
```
Here $3c-\kappa\le9$. For $c\le3$ this is immediate. Otherwise at least $2c-6$ components are six-vertex prisms as above, contributing three squares apiece. This gives the first inequality of (11).

**Bounding the remaining disagreements.** Orient each of the $n=|E_0|\le96-3j$ edges once. The columns of the map on skew weights, in the coordinates above the diagonal, are $G_p\wedge G_z$. Let $M$ be their Gram matrix. Its diagonal is 36 since $D_p,D_z$ are disjoint six-sets. For two edges sharing a vertex the absolute entry is at most six, since their other endpoints share at most one fringe neighbor. It is zero within a triangle. Thus for the row $pz$ at most $2(d_p+d_z)$ incident edges contribute, using $|H_p|=2+2d_p$.

For disjoint edges the entry is a two-by-two determinant of contact intersection sizes in $[0,2]$. Its absolute value is at most four. To exceed two, one product must be four, so the other edge can be oriented from $A_p$ to $A_z$, where
```math
 A_v=\{w\in O\setminus\{v\}:|D_v\cap D_w|=2\}.
```
We have $|A_v|\le12-d_v$. Of the fifteen pairs in $D_v$, three same-wing pairs already share $v$ and a vertex of $T$, and the $d_v$ adjacent pairs have just one common neighbor. Each remaining pair accounts for at most one $w$.

Let $x$ count ordered adjacencies in $E_0$ from $A_p$ to $A_z$, even if the sets overlap. Write $t_v$ for the number of $E_0$ neighbors of $v$ in $A_z$. No two distinct points of $A_z$ can have two common neighbors via these edges, since that would give an exterior square. Hence
```math
 8x-20|A_p|\le\sum_{v\in A_p}t_v(t_v-1)
 \le(12-d_z)(11-d_z)\le132-20d_z,
```
using $(t_v-4)(t_v-5)\ge0$ and $0\le d_z\le3$. Thus $x\le46.5-2.5(d_p+d_z)$.

The off-diagonal squared sum in row $pz$ is therefore at most
```math
 4\cdot95+(36-4)\cdot2(d_p+d_z)+(16-4)x
 \le938+34(d_p+d_z).
```
Since $\sum_{v\in O}d_v=36-3j$ and the exterior has degree eight, the total off-diagonal squared sum is at most $938n+9792$. For $n>0$, Cauchy on the nonzero eigenvalues of $M$ gives
```math
 (36n)^2\le(n-s)(1296n+938n+9792),\qquad
 s\le\frac{n(938n+9792)}{2234n+9792}\le\frac{96\cdot1040}{2336}<43 .
```
The fraction increases with $n$, and $s=0$ for $n=0$. This last estimate concerns only the at most 96 edge disagreements. The implication from a bound on $a_0+s$ precedes it.

**A further support restriction.** If $\Delta$ is nonzero, no column $G_p$ at an endpoint of its support can be independent of all the other endpoint columns together. Otherwise a linear functional isolating $p$ applied to $G\Delta G^t=0$ gives a dependence among the $G_z$ for $z\in H_p$, contrary to the independence argument for (5). In particular every fringe contact used by these endpoints is used at least twice.

### Testing representability with no selected vertices

The direct target is that for every graph in the question there is a qualifying choice $T,E,F$ with
```math
 \forall B\in J_R(\varnothing),\ \forall z\in O,\qquad
 B_{U,z}\in\mathop{\mathrm{span}}\nolimits_{\mathbb Q}\{G_p:p\in H_z\}.
```
This is exactly $a_0=0$. It allows nonzero columns. The known exterior shifts $B=LK$ satisfy it since $B_{UO}=GK$. Equation (11) would then give $m\le h\le590-3j$ for the chosen test. To get $550$ from the first inequality of (11) it would suffice in addition to have $s\le2+3j$ at that same triangle.

**Short witnesses on paper.** Fix $z$. For $i\in U$ let $v_i\in\mathbb Q^{H_z}$ be the indicator of $N(i)\cap H_z$, and put $y_i=B_{iz}$. Condition (5) holds if and only if
```math
 \sum_{i\in U} c_i v_i=0\quad\Longrightarrow\quad
 \sum_{i\in U} c_i y_i=0
 \qquad\text{for all }c\in\mathbb Q^U\text{ supported on at most four positions.} \tag{12}
```
In particular any failure has a witness in a single column. The bound concerns the size of one witness. Many identities can be required.

**Proof.** Necessity follows by pairing with the coefficient vector. For sufficiency, each $v_i$ is zero, a singleton $e_p$, or a pair $e_p+e_q$, since $i,z$ have at most two common neighbors. A pair occurs at most once since $p,q$ already share $z$. Each $p$ occurs six times. The points in $H_z$ are matched in pairs by the triangles through $z$. Matched points never occur together since they are adjacent and already share $z$.

Assume (12). Zero rows have value zero and equal rows have equal values. Write $y_p$ for the value on a singleton and $y_{pq}$ for the value on a pair when present. For every $p$ with a singleton put $k_p=y_p$. A pair of such points satisfies $y_{pq}=k_p+k_q$ by the three-row relation. If $|H_z|\le6$, every point has a singleton since it can occur in at most $|H_z|-2$ pairs.

It remains to treat $|H_z|=8$. Any point without a singleton occurs in every pair except the one with its mate. The points with singletons are precisely the endpoints of missing nonmate pairs, so there are either none or at least two.

If there are at least two, each point $p$ without a singleton has a pair with some point $r$ having one. Put $k_p=y_{pr}-y_r$. This does not depend on $r$ by the four-row relation comparing two choices. For two points $p,q$ without singletons occurring together, a common such $r$ gives $y_{pq}=y_{pr}+y_{qr}-2y_r$ by (12). If no common $r$ exists, the only points with singletons are the respective mates of $p,q$. Choose $a,b$ from the two other matched pairs, one from each. Each of $pa,ab,bq$ has a common singleton neighbor for its endpoints, so its value is already the sum of their coefficients. Now $y_{pq}=y_{pa}-y_{ab}+y_{bq}$ by (12).

If there are no singletons, all pairs between the four matched pairs occur. Choose one representative from each matched pair. On the first three representatives solve $y_{pq}=k_p+k_q$ using division by two. The fourth coefficient obtained by subtracting a known coefficient from a pair value is independent of the choice by the alternating four-cycle relation. Finally for mates $p,p'$ the difference $y_{p'r}-y_{pr}$ is independent of $r$ outside their matched pair by the same relation. Adding this difference to $k_p$ defines the mate coefficient, and applying the difference formula at both ends covers every pair. This proves (5). $\square$

There is a simpler necessary test on at least $24+3j$ of the sixty columns. Indeed $\sum_z d_z=36-3j$, so at least that many vertices have $d_z=0$. At each such $z$ there is exactly one exterior triangle $zpq$. The sets $D_p,D_q$ are disjoint, and the wing sums make the two coefficients opposite. Thus (5) there is exactly
```math
 B_{U,z}\in \mathbb Q(G_p-G_q).
```
One nonzero entry outside $D_p\cup D_q$ or a difference of values inside either set would already witness failure at this test.

The open step is to deduce (12) from the **global** equations of $J_R(\varnothing)$ for one qualifying test per graph. Equivalently, every functional in (12) must lie in the span of the scalar equations of (10) together with steps 1 and 2 defining the rectangle. No representation at any other vertex may be assumed.

### Reading exterior sides directly

Work over $\mathbb Q$ with one number $b(Q)$ on each square. Write $b(x,y)$ for the value on the unique square with diagonal $xy$, using zero on edges and repeated points. The assignments considered here are exactly those of $J=J_R(\varnothing)$ in (11). Squares with a diagonal in $W$ have value zero. Retain the equations against $R$ and the neighbor sums
```math
 \sum_{v\sim x} b(v,y)=\sum_{v\sim y} b(x,v).
```
The row sums already vanish since they are constant by commutation and zero at $T$. In fact $b(t,z)=0$ for $t\in T,z\in O$ because the opposite diagonal lies in the wing of $t$. Taking $x=t$ in the neighbor sums shows that the values $b(i,z)$ sum to zero separately on each wing.

Here is a separate sufficient condition for the numerical target. For every such assignment, seek one number $t_e$ per edge inside $O$, with
```math
 b(Q)=\sum_{\substack{e\text{ side of }Q\\e\subset O}} t_e
 \quad\text{on every square meeting }W. \tag{13}
```
This leaves the values on the squares wholly in $O$ unspecified. A square with one exterior side $e$ prescribes $t_e$ directly. A square with two exterior sides $e,f$ prescribes $t_e+t_f$. Those two sides meet. All squares with no exterior sides have a diagonal in $W$. Write $b_e$ for any reading of the first type and $b_{ef}$ for the reading of the second type when available.

**A local test for (13) on paper.** For each exterior edge $e$, form the following readings wherever the displayed values exist.
```math
 b_e,\qquad b_{ef}-b_f,\qquad
 \frac{b_{ef}+b_{eg}-b_{fg}}{2}.
```
For the last reading take three distinct exterior edges incident to a common vertex. Then (13) holds exactly when all readings of each edge agree, including readings made at opposite ends. Every edge has a reading. In particular failure has a witness involving at most six squares.

To prove this, fix $z\in O$ and consider the eight exterior edges through $z$. Join two when their two-side reading exists. Call an edge marked when it has a one-side reading. For an unmarked $e=zp$, at least five vertices of $U$ are adjacent to $p$ and outside the triangle on $e$. Each is matched by a square on $e$ to a different exterior neighbor of $z$, since matching to a fringe vertex would mark $e$. Thus each unmarked point in this eight-vertex graph has degree at least five. If it has a marked neighbor, subtraction gives a reading. Otherwise choose a neighbor, also unmarked. They have a common neighbor by the two degree bounds, giving a reading by the third formula.

Necessity follows by substitution. For sufficiency assign the common reading to each edge. Every equation involving a marked edge holds by the first two formulas. For two adjacent unmarked points use a common neighbor again. Adding the two readings from that triangle gives their prescribed sum. This proves existence and uniqueness.

**What the neighbor sums force.** Suppose (13) holds for a particular assignment. Put $s_z=\sum_{p\in O,\ p\sim z}t_{pz}$. For $i\in U$ let $m_{iz}$ equal $t_{pz}$ when $i,z,p$ form a triangle with $p\in O$, and zero otherwise. Then
```math
 b(i,z)=\sum_{\substack{p\sim i,\ p\sim z\\ p\in O}} t_{pz}-m_{iz}. \tag{14}
```
For a nonedge this is (13). For an edge the correction cancels the sole possible summand.

Take the two contacts $i,k$ of $z$ in a single wing. Their only common neighbors are $z$ and the corresponding vertex of $T$. In the neighbor sums at $i,k$ only terms through $O$ can contribute. Insert (14). The double sums over paths $i,p,q,k$ with $p,q\in O$ agree term by term under reversal because $t_{pq}=t_{qp}$. The only correction on either side is at $z$, so $m_{iz}=m_{kz}$. Summing (14) over this wing gives $m_{iz}+m_{kz}=2s_z$ since each $p$ has two contacts there. Consequently both corrections equal $s_z$.

It follows that $s_z=0$ whenever $d_z>0$, using a contact paired in $U$. On every exterior edge $pz$ completed in $U$ we have $t_{pz}=s_z=s_p$. Hence a nonzero $s_z$ must persist on a whole component of the graph of these edges, with all vertices of degree six. Each such component has size at least 36 by the [induced edge bound](derivations/outer_support.md#choosing-the-columns-in-order), since $6n\le3n+n^2/12$. At most one can occur in $O$. In fact its cut within $O$ has at least $5n-n^2/12$ edges by the same inequality. Only exterior triangles cross, each contributing at most two edges, so $n(60-n)/12\le64-2j$, giving $n\ge42$.

If all $s_z$ vanish, (14) gives (5) directly. If $s_z\ne0$, let $zpq$ be the only exterior triangle through $z$. Among the eighteen fringe vertices outside $D_z\cup D_p\cup D_q$, at least nine have at most one neighbor in $D_z$, since the six points of $D_z$ have a total of eighteen fringe neighbors counted with multiplicity. For each of these $i$, formula (14) gives
```math
 b(i,z)=(2-|N(i)\cap D_z|)s_z\ne0 .
```
Thus the possible exception really would violate (5). Under (13), checking a single such value at one vertex of the possible six-regular component would settle the exception. The numerical bound below already includes its cost.

**Conditional consequence on paper.** If (13) holds for every $B\in J$ at one qualifying choice per graph, then at that choice
```math
 \boxed{m\le h\le549-3j.} \tag{15}
```
Indeed, once $s$ is known, the weights on the edges of exterior triangles have prescribed vertex sums $-5s_z$. At $d_z=0$ the other six edges have weight $s_z$, and at $d_z>0$ the other weights and $s_z$ all vanish. As in (11) this leaves $36-3j$ free values. These and the possible extra scalar determine every square meeting $W$. Two assignments agreeing there differ by a member of $C^o$. Hence (1), the principal estimate and the paper bound on $C^o$ give
```math
 h\le486-\kappa+1+36-3j+17+3c\le549-3j.
```
The same argument permits one more independent difference of readings for a ceiling of $550$, by first imposing that difference as zero if its vanishing forces agreement of all readings.

The missing implication is that the global equations force agreement of the readings. Neither (13) nor (5) is assumed in the definition of $J$. Condition (13) permits the one common correction above and asks for agreement between ends even on edges with no one-side reading. No equivalence to (5) alone is claimed.

### Which missing squares can be recovered

**Propagation from the neighbor sums, on paper.** Fix any $i$ in the fringe and choose either of its neighbors $k$ in another wing. Give arbitrary rational weights to the exterior edges. Suppose (13) holds except possibly on the following two families, simultaneously.

* Squares with $i$ as their only fringe vertex and the other three vertices in $O$.
* Squares with side $ik$ and the other two vertices in $O$.

Then the same weights satisfy (13) on **every** square meeting $W$. In particular these two families can be omitted from the test for (13) for any one such choice. The hypothesis on the other squares is essential to this deduction.

**Two identities for errors.** For $u\in U,z\in O$ let $e_{uz}$ be the value on the square with diagonal $uz$ minus the sum of its exterior sides. Put $e_{uz}=0$ on adjacent pairs. Keep $m_{uz},s_z$ from (14) and write
```math
 f_{uz}=\begin{cases}m_{uz}-s_z&u\sim z,\\0&u\not\sim z,\end{cases}
 \qquad g_{uz}=e_{uz}-f_{uz}.
```
For each wing $A$ and all $u,v\in U$,
```math
 \sum_{u\in A}g_{uz}=0,\qquad
 \sum_{z\in P_v}g_{uz}=\sum_{z\in P_u}g_{vz}. \tag{16}
```
Indeed $b(u,z)-g_{uz}$ is the sum over paths $u,p,z$ with $p\in O$, counting $t_{pz}$ on each, less $s_z$ when $u\sim z$. Summing over a wing gives $2s_z-2s_z=0$. Summing over $z\in P_v$ counts the same weights in both directions along paths $u,p,z,v$ and subtracts the same $s_z$ on common contacts. Subtraction from the original equations proves (16). Also $\sum_{z\in O}g_{uz}=0$ since $\sum_{p\in P_u}s_p$ cancels in the row sum.

Call $u$ clean when all its $e_{uz}$ vanish. At any $z$ with two clean contacts $u,v$ in the same wing, $f_{uz}=f_{vz}$ by (16) since $`P_u\cap P_v=\{z\}`$. This equality holds even if the wing has errors at other vertices. In an entirely clean wing the first identity then makes $f$ zero throughout that wing.

For a clean $v$ and a different entirely clean wing $C$, (16) gives
```math
 \sum_{z\in P_v\cap P_w} f_{vz}=0\qquad (w\in C).
```
Each nonzero $f_{vz}$ thus requires an opposite value in $P_v$ for each of the two contacts of $z$ in $C$. Those two partners are distinct, since $z$ and a partner already share $v$. With two other entirely clean wings this gives four distinct partners. Counting both signs shows that the row of $f$ at $v$ is zero or has at least four nonzero entries with one other clean wing, at least eight with two.

**First recover the squares on $`ik`$.** Write $A,B,C$ for the wings containing $i$, containing $k$ and containing neither, respectively. All rows except possibly $i,k$ are clean. The errors in row $k$ are supported on $P_i$, by the other side of a square on $ik$. For any $`v\in B\setminus\{k\}`$, the only possible nonzero $f_{vz}$ have
```math
 z\in (P_v\cap P_i)\cup(P_v\cap P_k).
```
Indeed otherwise the two contacts of $z$ in $B$ are clean and the wing sum has no error there. The first intersection has at most two points and the second at most one. Since $C$ is entirely clean the four-entry minimum forces $f_{vz}=0$ for all such $v$. Now the $B$ wing sum in (16) gives $g_{kz}=0$ everywhere. As $e$ and $f$ have disjoint support, all errors on $ik$ vanish.

**Recover the squares with just $`i`$ in the fringe.** Now both $B$ and $C$ are entirely clean. Write $r_z=e_{iz}$. Whenever $r_z\ne0$, both common neighbors of $i,z$ are in $O$. In particular $z$ lies outside $P_i$ and the three $P_u$ for $u\in N(i)\cap U$. Each of these four sets has ten elements. The set for the mate of $i$ misses $P_i$, the other two meet $P_i$ in at most one each, and any pair among the three meets in at most one since the corresponding vertices share $i$. Their union therefore has size at least $40-5=35$. At most 25 values $r_z$ can be nonzero.

Draw one edge between the two contacts of $z$ in $A$ for each nonzero $r_z$. This graph is simple because the contacts already share their wing vertex in $T$. Neither endpoint is $i$. At both endpoints $v$ we have $f_{vz}=r_z/2$, by equality of the two corrections and (16). Consequently each vertex incident to an edge has at least eight nonzero entries of $f$. At most one of them lies in $P_i$. At every remaining nonzero entry the same two-contact argument gives $r_z=2f_{vz}\ne0$. Thus every nonisolated vertex has degree at least seven. A nonempty simple graph with this property needs at least eight nonisolated vertices and 28 edges, contradicting the bound 25. This proves the assertion. $\square$

The result uses no assumption on a column of $B$ other than the original equations. It does assume a common assignment of edge weights on the unomitted squares. Applying the assertion to different $i$ does not justify omitting all families at once.

**Scattered errors.** For arbitrary weights, either every $e_{uz}$ is zero or at least four of these entries are nonzero. A square with one fringe vertex contributes one entry if wrong and a square with two adjacent fringe vertices contributes two if wrong. In particular any three squares with just one fringe vertex each can be omitted from (13) together, regardless of their locations.

Suppose there are at most three nonzero entries. Within any wing, a clean row $v$ can have $f_{vz}\ne0$ only when there is an error in column $z$ of that wing or the other contact in that wing is a row with an error. Each such row shares at most one exterior contact with $v$.

If only one wing has errors, this gives at most six positions for a clean row. The minimum of eight from (16) thus makes every clean row zero in $g$. If just one row has errors the wing sums suffice. Otherwise some row $i$ has a single error. In addition to this one noncontact, its row in $g$ can have at most four nonzero contacts, from at most two other error columns and at most two other rows with errors. Any contact of the same sign as the noncontact needs four distinct contacts of the other sign by the sums against the two clean wings, impossible. If all contacts have the opposite sign, each would need the single noncontact to share all four of its labels in those wings, also impossible. The row sum excludes a lone nonzero entry.

If two wings have errors, one of them has only one error. Its clean rows have at most two positions each and need four by the untouched wing. Again the wing sums give a contradiction.

If all three wings have errors, each has one. In each wing with error $e_{iz}\ne0$, let $v,w$ be the two contacts of $z$ there. A clean row other than $v,w$ has at most one possible position, so vanishes in $g$ by its row sum. Thus each wing has at most three nonzero rows. But $f_{vz}=e_{iz}/2\ne0$, and the row at $v$ has only one other possible position $z'$, a common contact of $v,i$. By the row sum this position occurs and the two values are opposite. The points $z,z'$ already share $v$, so in at least one of the two other wings their pairs of contacts are disjoint. Equation (16) applied to $v$ and each of those four contacts forces four nonzero rows in that wing. This is the last contradiction. $\square$

### Why one wing is insufficient

**Limit of a partial test, on paper.** Fix any hypothetical graph, triangle, qualifying choice of $E,F$ and one whole wing $A_1$. Keep the square rule, $B_{WW}=0$, centering and the equations against $R$. Require neighbor balance on all pairs in $W$, on $T\times O$ and on $A_1\times O$. There are rational assignments passing all these tests that fail (5) at some exterior vertex. The same holds for (13). These statements concern the partial system only. The assignments need not balance the other two wings against $O$ or pairs inside $O$.

Here is a count by scalar elimination. Write $q=171+3j+\kappa$. There are $1296-3j$ mixed square values and $q$ exterior square values by the [census](exterior_squares.md#the-census). Each mixed value is visible in $Y=B_{UO}$. Start with all these numbers free, extending by zero on the other squares.

**Cost of the partial test.** Write $D=AB-BA$ for the differences of neighbor sums. This array is skew and vanishes on edges. Indeed on an edge the square matching pairs the terms at its two ends with equal values. Impose the 180 wing sums of $Y$, the 96 row sums outside $T$, and at most 12 pairings with $R$. This costs at most 288 equations. Then $D$ vanishes on rows of $T$, its row sums vanish, and
```math
 AD+DA+D=0
```
by $A^2+A=12I+2\mathbf1\mathbf1^t$ and centering. At a row of $T$ this identity says that the rows of $D$ in the corresponding wing sum to zero.

Thus for $D_{UU}=0$ it suffices to keep eleven points per wing and test pairs among those 33 points. At least $54-9=45$ edges remain by cubicity, leaving at most $\binom{33}2-45=483$ tests. Now the identity on $U\times U$ gives
```math
 \sum_{z\in P_v}D(u,z)=\sum_{z\in P_u}D(v,z)\qquad (u,v\in U).
```
Test eleven rows of $A_1$ against $O$ in order. At row $k$, say $u$, the 50 positions outside $P_u$ sum to zero, and so do their sums on $P_v$ for each of the $k-1$ previously cleared rows $v$. These $k$ sums are independent as functions of the 50 positions. Identify $O\setminus P_u$ with the edges on $`A_1\setminus\{u\}`$ other than mate pairs. Its eleven unsigned incidence rows are independent, since a dependence changes sign on each edge of a connected graph containing a triangle. Half their sum is the constant row, and at most ten of them have been used. Hence $50-k$ more entries suffice. The twelfth row follows by summing the wing.

The total cost is at most $288+483+\sum_{k=1}^{11}(50-k)=1255$. Ordinary elimination therefore leaves at least
```math
 q+41-3j \tag{17}
```
free rational values. For (13) this already suffices. Its deduction of $m_{iz}=s_z$ used only the wing sums and balances within $U$. Thus (13) allows at most $37-3j$ mixed values to be chosen freely, even allowing all $q$ exterior values. In fact one can set every exterior square to zero in this comparison.

**Cost of representing the mixed values by (5).** There are $\sum_z(|H_z|-1)=132-6j$ coefficients after the sum at each $z$ is imposed. The row sums of $Y$ remove at least nine more. To see this, write $b$ for the number of components on $O$ using only edges of exterior triangles. We have $b\le20$ since each vertex lies on such a triangle. Also $c\le6$ since each fringe component has an even positive number of points in each wing.

For $x\in\mathbb Q^U$ put $l_p=\sum_{i\in D_p}x_i$. Impose the three zero wing sums on $x$, zero sums on $c-1$ fringe components, and equality of $l_p$ at representatives of the $b$ exterior components. This leaves at least $36-3-(c-1)-(b-1)\ge9$ free choices. If the combination of row sums with multipliers $x_i$ vanishes identically in the coefficients, then $l_p=l_q$ for $p,q\in H_z$ by varying two coefficients oppositely. Every edge of an exterior triangle occurs this way. Thus $l$ is constant everywhere and zero by $\sum_p l_p=10\sum_i x_i=0$.

Extend $x$ by zero off $U$. Then $Ax$ vanishes off $U$, and on $U$ we have $12x=(D_U^2+D_U)x$ with $D_U=A_{UU}$. Each value is the average over the three neighbors and nine two-step walks in the fringe. A maximum in each component propagates to all its neighbors, so $x$ is constant there. All component sums vanish, including the last by the wing sums. Thus $x=0$, proving independence of the indicated combinations. The mixed values in (5) cost at most $123-6j$.

**How many exterior values can remain once $`Y`$ is fixed?** At $z\in O$ the balances against $A_1$ prescribe the sums of exterior square values through $z$ grouped by the two contacts of the opposite vertex in $A_1$. All other terms are already known from $Y$. We show that these sums recover at least 85 of the $q$ exterior values from the others.

Order $O$ and assign each exterior square to its earliest vertex. At $z$ subtract the values already read. The $m_z$ squares assigned here give $m_z$ distinct edges on $A_1$, using the two contacts of the opposite vertex. The resulting graph is simple, and $m_z\le |L_z|\le15$ by the [single column count](derivations/outer_support.md#a-restriction-on-the-support-of-a-single-column). From the vertex sums of any such graph with $m$ edges one can eliminate at least
```math
 \frac{m(35-m)}{50}
```
edge values. Indeed a connected component on $v$ vertices with edges supplies $v-1$ independent sums if bipartite, $v$ otherwise, by the alternating sign argument. If the total number $r$ of independent sums is at most four, each component has at most $3/2$ times as many edges as independent sums by the bounds $v^2/4$ and $\binom v2$ respectively (round down). This suffices for $m\ge2$, and one edge is immediate. If $r=5$ there are at most ten edges by the same bounds, including the disconnected case. For $r\ge6$ use $m\le15$. The displayed function increases up to 15.

Average over a uniform order. There are $q$ assigned squares in total. For two distinct squares through $z$ the probability of both being assigned there is at most $1/6$, since they share at most one other vertex. Three shared vertices would determine a common path of length two and hence the same square. Therefore
```math
 \mathbb E\sum_z m_z(m_z-1)
 \le \frac16\sum_z |L_z|(|L_z|-1)
 \le \frac{14}{6}\,4q .
```
Some order thus eliminates at least $(34-56/6)q/50=37q/75>84$ values, since $q\ge171$. At each step the uneliminated values can be supplied freely to read the rest, so later steps have no unknown terms from earlier squares.

Consequently assignments satisfying (5) under the partial tests cost at most
```math
 123-6j+q-85=q+38-6j
```
free values, strictly fewer than (17). This proves the claimed failure of (5) even if one adds any $2+3j$ further scalar homogeneous linear equations to the partial tests. The argument does not assert that a graph exists or that the full equations admit a failure. $\square$

### What the exterior balances recover

**A sufficient test for full balance, on paper.** Take the preceding one-wing test and now impose neighbor balance on $O\times O$. There is a choice of at most **36 individual comparisons** between the second wing and $O$, made from the graph alone, which completes the entire system. No comparisons between the third wing and $O$ need be added. This recovers the equations defining $J$, leaving their implication for (5) open.

Even inside $O$, the comparisons on any forest of nonedges may be omitted. The rows of $D_{OO}$ sum to zero since the full rows sum to zero and the entries against each wing sum to zero. A leaf of the forest has only one possible nonzero entry, which must vanish. Repeat after deleting that leaf.

Index the first wing by $a_1,\ldots,a_{12}$ and write $b_i,c_i$ for the neighbors of $a_i$ in the second and third wings. All differences $D$ now vanish except possibly between the last two wings and $O$, and in the transposed positions. Since the row of $D$ at $a_i$ vanishes, $AD+DA+D=0$ on this row gives
```math
 D(b_i,z)=-D(c_i,z)=r_z(i).
```
Put $v_z(i)=\mathbf1_{b_i\sim z}-\mathbf1_{c_i\sim z}$. Both $r_z$ and $v_z$ sum to zero. The same identity on $O\times O$ gives the reciprocity rule
```math
 v_z\cdot r_w=v_w\cdot r_z. \tag{18}
```

The vectors $v_z$ span the sum-zero hyperplane in $\mathbb Q^{12}$. Indeed if $x$ in that hyperplane is perpendicular to all of them, put $x_i$ on $b_i$, $-x_i$ on $c_i$ and zero elsewhere. As above, the adjacency sum vanishes off $U$ and the averaging identity forces constancy in every fringe component. Each component contains a point $a_i$ with value zero. Thus $x=0$.

It follows directly from (18) that $r_z=S v_z$ for a symmetric array $S$ with zero row sums. Any relation among the $v_z$ holds among the $r_z$ by pairing against every $v_w$. This defines the linear map on the hyperplane, symmetric by (18), and we give it value zero on the constant vector.

**Five independent comparisons already hold in each row.** Fix $i$. Among the ten $z\in P_{b_i}$ at most one also belongs to $P_{c_i}$ since $b_i,c_i$ share $a_i$. Take nine of the others. Their $v_z$ all have entry 1 at $i$. In each other coordinate there is at most one $+1$ among the nine vectors, since two second-wing points share their wing vertex, and at most two $-1$ by the common-neighbor bound. We claim the nine vectors span at least five dimensions.

Otherwise choose at most four coordinates other than $i$ whose rows span all the rows on these nine columns. This is possible since the coordinates of each column sum to zero. The constant row 1 is a linear combination of the chosen rows. Each column must therefore use at least one chosen position, and there are at most twelve nonzero positions in total. At least six columns use just one. In such columns the sole entry fixes the coefficient of its row to $+1$ or $-1$, so each row serves at most two such columns. If all chosen coefficients have absolute value one, their combination has total sum at most eight, since $|\sum_z v_z(k)|\le2$ for each chosen row $k$ over the nine columns. This contradicts the required sum nine.

Hence exactly three rows serve the single-entry columns, twice each, and a fourth row remains. The other three columns must use exactly two positions each and all twelve available positions must occur. The three serving rows have each used two negative entries, so their coefficients are $-1$ and their remaining entries are positive. Each of the other three columns therefore needs the fourth row, whose contribution must be 2 each time. This requires three equal nonzero entries in that row, impossible.

Now $D$ vanishes on edges, so row $i$ of $S$ is perpendicular to those nine vectors as well as to the constant vector. It has at most $12-5-1=6$ free values. Choose independent entries determining $S$ from above the diagonal, possible since the diagonal follows by row sums. Each chosen entry is seen in two rows by symmetry and each row sees at most six, giving at most $12\cdot6/2=36$ entries. Finally the comparisons $D(b_i,z)$ determine $S$ by spanning. Selecting independent comparisons among them gives the asserted test. $\square$

### Testing representability at a few vertices

Call a set $P\subseteq O$ sufficient if every $B\in J$ satisfying (5) at all $z\in P$ satisfies it throughout $O$. This asks for propagation of membership in the local spans. The coefficients can differ from vertex to vertex. It does not require the selected columns to be zero.

For such a set,
```math
 a_0\le \sum_{z\in P}(26-2d_z),\qquad h\le590-3j+\sum_{z\in P}(26-2d_z).
```
Indeed $Y_{*,z}$ vanishes at its six contacts and has three independent wing sums on the other thirty positions. In this 27-dimensional ambient space the represented columns form a subspace of dimension $|H_z|-1=1+2d_z$. Each $G_p$ for $p\in H_z$ has disjoint support from $G_z$, has two entries per wing, and these columns are independent by (5). Thus exactly one condition on their coefficients imposes all three sums. Passing to the quotient costs at most $26-2d_z$ dimensions, even if the actual column image is smaller than the ambient space. By sufficiency the selected quotients together detect the entire image defining $a_0$. Apply (11).

In particular a sufficient set of size five gives $h\le720$. A sufficient set of size three gives $h\le722$ even without the Gram estimate, using just $s\le96-3j$ in (11). A single sufficient vertex gives $h\le616-3j-2d_z$ with the Gram estimate. Existence of any of these small sufficient sets remains open.

One can seek linear identities directly. For $z\in O$ take the functionals $`Y\mapsto u^tY_{*,z}`$ for all $u$ annihilating the $G_p$ with $p\in H_z$. Sufficiency is equivalent to expressing all these functionals as combinations of those at $P$ and the scalar equations defining $`\mathcal Y_*(\varnothing)`$ in (10). This follows by taking annihilators of the common kernel. Using (8) in place of (10) would prove a stronger statement. A failure for (8) alone need not extend to an actual $B$.

### Formalized bounds on the commuting space

[OuterDual.lean](../lean/Conway99/OuterDual.lean) proves `outer_dual_identity` in (1). The test in `outer_lift_iff` uses all of $C$, equivalent to $C_0$ here by orthogonality to $J-I-A$.

[OuterPrincipal.lean](../lean/Conway99/OuterPrincipal.lean) and [OuterPins.lean](../lean/Conway99/OuterPins.lean) prove the following bounds for every qualifying test. In the last row $u,v$ can be any adjacent fringe vertices.

| Theorem | Upper bound on $h$ |
|---|---|
| `outer_principal_bound` | $486+\dim J_R(\varnothing)$ |
| `outer_one_bound` | $`535+\dim J_R(\{u\})`$ |
| `outer_two_bound` | $`575+\dim J_R(\{u,v\})`$ |

The cost for the first pin is at most $`(|A_u|-1)_+`$, where $A_u$ consists of exterior nonneighbors whose opposite diagonal meets $O$. For the next it is at most $`(|A_v\setminus N(u)|-1)_+`$. The uniform cardinality bounds are 50 and 41.

[OuterRectangle.lean](../lean/Conway99/OuterRectangle.lean) proves `outer_rectangle_bound` using the dimension of the **actual** fringe-column image plus $\lfloor\sum\gamma_z/4\rfloor$. With $|A_u|\le47$, `outer_rectangle_targets` gives $h,m<550$ at cost at most 17 and $h,m<600$ at cost at most 67. For adjacent pins `outer_rectangle_pair` gives $h,m<600$ if the two pin costs above sum to at most 85 and the remaining rectangle cost is at most 28. Existence of a qualifying low-cost choice remains open. The separate relaxation $\mathcal Y(S)$, the $\tau,\kappa$ counts and the exterior shift arguments are on paper.

## Verification of the Lean results

`lake build +Conway99.OuterTest` succeeded. All 42 theorem and lemma declarations in the two files passed the axiom audit with only `propext`, `Classical.choice` and `Quot.sound`. The joint export passed `lake check --from-export … --paranoid` with the Lean paranoid, con-leche, con-ron and Lean default kernels. An independent reviewer checked the compiled statements and definitions against O2–O3 without reading the proofs.

`lake build +Conway99.OuterRectangle +Conway99.NeighborModeLast` succeeded. The joint export included 204 public lemmas and theorems across 36 modules, including `line_seven`, `line_saving`, `line_test_bound`, `line_limits` and the pin and rectangle bounds. All 204 passed `#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`. The export passed `lake check --from-export … --paranoid` with all four kernels. A fresh reviewer checked the compiled statements and definitions against the locked graph and O2–O3 without reading proofs. The equivalence of ordered and unordered pairs uses `outer_pair_kernel`.
