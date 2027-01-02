# Surfaces outside a triangle

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) for every finite simple graph with Mathlib parameters $99,14,1,2$, including graphs with trivial automorphism group. Let $T$ be any triangle. Call the vertices outside $T$ and without a neighbor on $T$ the outer vertices. Work over the rationals. A closed surface here is a weight on triangles and induced squares with sum zero over the faces incident to each edge. All incidence coefficients are positive.

Test whether the space of closed surfaces using only outer vertices has dimension at most 100. If so, try to bound by $2+k$ the additional number of [rational period classes](rational_surfaces.md) needed beyond such surfaces for at least one $T$. Together these would imply $m\le400$ by [`period_rank`](../../lean/Conway99/BalancedPeriods.lean), where $m$ and $k$ denote the square and edge kernel dimensions. The current [upper bound](edge_rank.md) is 741.

The approach is to project onto the kernel of the incidence matrix in each vertex link, then count how often different faces can contribute to one projection. The following calculations are unchecked unless a Lean statement is specified.

## Degrees at a vertex

The vertices outside $T$ consist of 36 neighbors $U$ of $T$, divided into three sets of 12, and the 60 outer vertices $O$. The induced graph on $U$ is cubic. Each vertex there has a mate within its own set and one neighbor in each other set, by the two common neighbor rule. Each $x\in O$ has two neighbors in each set and eight in $O$. Write $D_x=N(x)\cap U$, and let $d_x$ be the number of edges within $D_x$. These form a matching, so $0\le d_x\le3$.

The outer link $L_x$ has the eight neighbors of $x$ in $O$ as vertices. A pair is joined if it completes to a triangle or square at $x$ entirely in $O$. There are exactly $1+d_x$ triangle edges. Indeed the seven triangles through $x$ include $d_x$ using two vertices in $U$ and $6-2d_x$ using one.

Let $n_x=|E(L_x)|$. For $a\in U\setminus D_x$ the two neighbors common to $a,x$ are in $O$ or $U$. The number of them in $U$ is $l_a=|N(a)\cap D_x|$. A missing link edge corresponds bijectively to an $a$ with $l_a=0$, since the other common neighbor of the two outer labels cannot be in $T$. There are thirty such candidates and $\sum_a l_a=18-2d_x$ by cubicity. Consequently
```math
 n_x=16-2d_x-|\{a:l_a=2\}|\le16-2d_x .
```
No vertex of $L_x$ is isolated. For an edge $xy$ in $O$ the common triangle either lies in $O$, or its third vertex is in $U$. In the second case the two sets of twelve neighbors of $x,y$ outside the triangle are matched by the twelve squares on $xy$. Seven of each set are in $O$, hence at least two matches have both ends in $O$.

## Local projection inequality

For a finite set of faces of sizes three and four with the incidence rule above, let $P$ be the orthogonal projection onto the kernel of the unsigned edge by face incidence matrix. The link restriction of each vector in this kernel is in the kernel of the **unsigned** vertex by edge incidence matrix of the corresponding link. Let $c_{xf}$ be the diagonal of the latter kernel projection at the edge for face $f$ in the link of $x$.

For a face $f$ let $p_f=P_{ff}$ and $a=P e_f$. Then $`\|a\|^2=p_f`$ and $a_f=p_f$. At each $x\in f$,
```math
 p_f^2 \le c_{xf}\sum_{g\ni x}a_g^2
```
by projecting the coordinate vector and applying Cauchy–Schwarz. If any $c_{xf}=0$ we have $p_f=0$. Otherwise divide by $c_{xf}$ and sum. Distinct faces share at most two vertices, since each nonedge occurs in a unique square and triangles are unique at an edge. With $s=|f|$ this gives
```math
 p_f^2\sum_{x\in f}1/c_{xf}\le 2p_f+(s-2)p_f^2 .
```
Use Cauchy–Schwarz on the positive numbers $1/c_{xf}-(s-2)/s$ and their reciprocals. The resulting estimate, also valid at $p_f=0$, is
```math
 p_f\le \sum_{x\in f}\frac{2c_{xf}}{s(s-(s-2)c_{xf})}.
```
Summing over faces bounds the dimension of the kernel by a sum of contributions at individual vertices. A square contributes $c/(4(2-c))$ and a triangle $2c/(3(3-c))$ at that vertex.

## Eight labels

Let $r$ be the rank of the link incidence matrix, $d=d_x$, and $q=n_x-r$. Then $\sum_{f\ni x} c_{xf}=q$. If $c_{xf}\le u$ for all faces at $x$, put
```math
 a(u)=1/(4(2-u)),\qquad b(u)=2/(3(3-u)).
```
The contribution at $x$ is at most
```math
 a(u)q+(b(u)-a(u))u(1+d).
```

For a connected graph on $n$ vertices the unsigned incidence rank is $n$ unless it is bipartite, when the rank is $n-1$. Indeed the left kernel requires $v_i=-v_j$ along edges. Enlarging a graph can only raise a projection diagonal of this kernel on edges, by extending kernel vectors by zero. On $K_n$, symmetry and the trace give the common diagonal $(n-3)/(n-1)$ for $n\ge3$. On $K_{a,b}$ it is $(1-1/a)(1-1/b)$ by the same reasoning.

* If $r=8$, use $u=5/7$ and $q\le8-2d$. The contribution is at most $13/8-23d/72$.
* If $r=7$, use $u=3/5$ and $q\le9-2d$. Indeed a connected bipartite link gives at most $9/16$, and a disconnected link has components of size at most six since there is no isolated vertex. The resulting bound is $5/3-25d/84$.
* If $r\le6$, there are at least two bipartite components. Every nonbipartite component has size at most four, with kernel dimension at most two and diagonal at most $1/3$. Every bipartite component has size at most six and diagonal at most $4/9$. The total kernel dimension is at most four. To see the latter, if there is a nonbipartite component, there are at most five vertices left in at least two bipartite components, both forests. Otherwise a bipartite component of size $n$ has kernel dimension at most $(n-2)^2/4$, and $\sum(n-2)\le4$. Use $q\le4$ and $u=4/9$ to obtain at most $4a(4/9)+4(b(4/9)-a(4/9))\cdot4/9<11/12$.

In each case the contribution is at most $5/3-d_x/4$. Thus, on paper, the dimension $b(T)$ of all closed outer surfaces satisfies
```math
 \boxed{b(T)\le100-\tfrac14\sum_{x\in O}d_x=91+\tfrac34 P_T}
```
where $P_T$ is the number of triangles joined to $T$ by a perfect matching. The 36 edges between different parts of $U$ each have a unique triangle. It either uses one vertex of $O$, contributing to exactly one $d_x$, or uses one vertex in each part, accounting for three edges and one $P_T$. The latter alternative exhausts triangles within $U$ because mate edges already have their triangle on $T$.

The crude estimate is $b(T)\le100$. The [existing prism bound](grid_trade.md) gives an edge-independent refinement. Since $\sum_T P_T=2P\le1698$ over 231 triangles, some $T$ has $P_T\le7$, giving $b(T)\le96$. The total-square equation can only reduce the dimension further. The estimate concerns only outer surfaces. Passing to an upper bound on $m$ requires the next step.

## What is missing

Let $\gamma(T)$ be the dimension of rational periods $X$ for which there exist a scalar $a$ and edge weights $b$ on $O$ such that
```math
 X(q)=a+\sum_{e\in q} b_e \quad\text{for every outer square }q,\qquad
 \sum_{e\in t} b_e=0 \quad\text{for every outer triangle }t .
```
Here $X(q)$ is the common entry on the two diagonals. The definition uses existential edge weights, so only the dimension of the $X$ projection counts. By ordinary duality this is precisely the kernel of evaluation on closed outer surfaces with square sum zero. Thus $p\le b(T)+\gamma(T)$. A bound $\gamma(T)\le2+k$ for one triangle would suffice with $b(T)\le100$. The estimate $b(T)\le96$ would leave room for $\gamma(T)\le6+k$ at the same triangle.

[`outer_surfaces.py`](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/outer_surfaces.py) measured those evaluations for the first triangle of each fixed 243-vertex example. The two prime fields 1000003 and 65539 gave the same ranks. The third numerical column is the dimension of closed outer surfaces **after** imposing square sum zero. No rank computation in this table is a Lean proof.

|Graph|Triangle|Squares|Triangles|Closed, sum zero|Periods|Detected|Missed|
|---|---|---:|---:|---:|---:|---:|---:|
|G1|0,1,2|3555|300|2414|1484|1463|21|
|G2|0,1,2|3555|300|2414|378|367|11|
|G3|0,1,2|3555|300|2414|424|424|0|
|G4|0,1,2|3555|300|2414|613|613|0|
|G5|0,1,2|3519|306|2384|380|380|0|
|G6|0,1,2|3519|306|2384|148|148|0|
|G7|0,40,80|3501|312|2372|94|94|0|
|G8|0,27,54|3507|310|2376|171|171|0|

The space doing the detecting in these examples has dimension over 2300. Zero missed at six sampled triangles gives no size guarantee in the 99-vertex case. G1 and G2 also show why one should investigate the exceptional directions even when the outer space is large.

From `experiments` run the following command at each prime.

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B outer_surfaces.py --prime 1000003 1 2 3 4 5 6 7 8
```

## Verified statements

For **every** $G$ satisfying `G.IsSRGWith 99 14 1 2` and **every** triangle $T$, [`outer_surface_bound`](../../lean/Conway99/OuterSurfaces.lean) gives
```math
 \boxed{\dim_{\mathbb Q}\mathop{\mathrm{outerCycles}}(G,T)\le100}.
```
[`OuterFaces.lean`](../../lean/Conway99/OuterFaces.lean) fixes `OuterSurfaceBound`. A face is a subset of the outer vertices of size three or four, with exactly two neighbors at each vertex inside the subset. Each vertex set is counted once. The kernel uses unsigned incidence and imposes no total-square equation. This proves the estimate 100 above. The refinement using $P_T$ is still on paper.

[`OuterPeriods.lean`](../../lean/Conway99/OuterPeriods.lean) uses $d_T=\dim_{\mathbb Q}\mathop{\mathrm{missedPeriods}}(G,T)$, defined using **all** closed outer surfaces. This satisfies $d_T\le\gamma(T)$ and the two dimensions differ by at most one by restriction to the kernel of one linear functional. On paper $d_T$ corresponds to $a=0$ in the definition of $\gamma(T)$. The value of a matrix $X$ on face $f$ in the formalization is $\tfrac14\sum_{i,j\in f}X_{ij}$. For periods this is zero on triangles and the common entry on the two diagonals of a square, by `surface_triangle_value` and `surface_square_value`.

|Theorem|Conclusion|
|---|---|
|`missed_period_iff`|$X$ is a period and its values pair to zero with every closed outer surface if and only if $X$ lies in `missedPeriods`.|
|`outer_period_rank`|The image of evaluation has dimension at most 100.|
|`outer_square_bound`|$m+k\le398+d_T$.|
|`outer_square_four_hundred`|If $d_T\le2+k$, then $m\le400$.|

No estimate $d_T\le2+k$ has been proved. The numerical interval for $m$ alone is unchanged.

### Short proof used in Lean

[`outer_face_counts`](../../lean/Conway99/OuterSurfaces.lean) gives $n\le16$ and $n+2t\le18$ at every outer vertex, with $t$ the number of incident outer triangles. The eight labels $L=N(x)\cap O$ send 48 edges to the fringe $U$. At most six land in $D_x$, and at most $8-2t$ do so by counting matches inside $L$. Among thirty possible endpoints in $U\setminus D_x$, every double hit takes up a different one of the $\binom82$ label pairs which cannot occur in an outer face. This gives both inequalities. If a label belonged to no face, each of the other seven labels would require a distinct one of its six fringe neighbors. This proves `corner_covered`.

[`projected_face_bound`](../../lean/Conway99/OuterProjection.lean) uses the rational dot product and the trace of an idempotent. Put $D=s-(s-2)c$, with $c$ the local projection diagonal. For $r$ the local squared norm of the restricted global column and $p$ its diagonal, $p^2\le cr$ and $(Dp-2c)^2\ge0$ give
```math
 4p+(s-2)p^2\le s\left(r+2\frac{2c}{sD}\right).
```
Summing on a face and using the overlap estimate gives the local projection inequality above, including the case $c=0$.

[`OuterLink.charge`](../../lean/Conway99/OuterLinks.lean) avoids a component classification. A projection column at a link edge $ij$ has value $c$ there and squared norm $c$. The sum on the other edges meeting $ij$ is $-2c$. The sum on disjoint edges is $c$. The squared norm away from $ij$ is at least $(3c)^2/15$, hence $c\le5/8$. Let $q$ be the dimension of the link kernel.

* If the only potential satisfying $v_i+v_j=0$ on link edges is zero, the rows are independent. Thus $q+8\le n$. The charge is at most $2q/11+t/14\le5/3$.
* Otherwise take a nonzero such potential. If $v_i\ne0$, at most six other edges meet $ij$, since no third label can join both ends. Their squared norm is at least $4c^2/6$. If $v_i=0$, restrict to edges where both values vanish. These still have total weight zero, there are at most fifteen of them, and at most eight others meet $ij$. Indeed there are at least two nonzero labels since no label is isolated. Compare the entries on the other meeting edges to $-c/4$ and those on disjoint edges to $c/6$ by summing squared differences. The squared norm away from $ij$ is again at least $2c^2/3$. Thus $c\le3/5$, so $q\le3n/5$ by the trace. Integrality gives $q\le9$ and $q+t\le10$. The charge is at most $5q/28+5t/84\le5/3$.

The sum over 60 vertices is at most 100. There is no search over links or graphs in this argument.

### Checks

`lake build +Conway99.OuterPeriods` built the five modules. The seventeen statements checked with `#print axioms` used only `propext`, `Classical.choice` and `Quot.sound`. A `leanexport` replay using `lake env leanchecker-paranoid --from-export` accepted them. A separate proof-blind statement readback checked the outer space, parameters, quantifiers, evaluation and conditional conclusion.

## Retaining the extra surface equation

The `--all-cycles` option drops the condition that the square sum is zero, matching `outerCycles` exactly. On the first triangle of each example the dimension of that space increases by one. The number missed $d_T$ drops to 20 in G1 and 10 in G2 and stays at zero in G3 through G8. The results agreed over the same two primes.

For G1 and G2, every missed vector has a unique representation by outer edge weights in these fields. Add the faces containing exactly one fringe vertex $u$ to the outer faces. After subtracting the known outer edge weights, test the residual at $u$ modulo sums on the two edges through $u$. This tests whether the assignment can be extended to these faces. Pool the tests within connected components of the graph induced by the fringe. The ten pieces of the fringe are of size six in both examples.

|Graph|Missed on all outer cycles|Rank at each single $u$|Rank at each piece|Rank after the first $i$ pieces in script order, $1\le i\le10$|
|---|---:|---:|---:|---:|
|G1|20|11|11|$10+i$|
|G2|10|1|1|$i$|

Only one triangle per graph was used. All results of this table matched over both fields. The formula for total rank concerns this ordering. In particular no count of pieces alone has been shown to control the rank. See [the extension argument](outer_loads.md) for a different use of components, on the **row transfers** of a 99-vertex graph.

```sh
for q in 1000003 65539
do
  uv run --no-project --with python-flint --with numpy --with scipy python -B outer_surfaces.py --all-cycles --prime "$q" 1 2 3 4 5 6 7 8
  uv run --no-project --with python-flint --with numpy --with scipy python -B outer_surfaces.py --layers --prime "$q" 1 2
done
```
