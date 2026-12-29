# Frankl's union-closed sets conjecture

**Partial result.** The [locked statement](lean/Frankl/Statement.lean) asks whether every finite family of distinct sets closed under pairwise unions, with at least one nonempty member, has a point in at least half the members. See the [statement and source](docs/statement.md) and [literature review](docs/literature.md).

[Frankl.conjecture_iff](lean/Frankl/Reduction.lean) reduces this to ruling out a smallest finite counterexample. One can retain a witness to nonemptiness and a distinguishing coordinate for each pair of members, including when some members are infinite. For the resulting finite family $F$ we minimize the number of members, then the number of points used. All auxiliary families use the same ambient type as $F$. The parameters $r,n,t,c$ are natural numbers. The conditions below are necessary for every such $F$.

## Deleting several members

Write $d_G(x)$ for the number of members of $G$ containing $x$. Let $`T_c(G)=\{x:d_G(x)>c\}`$. Define $J_G(T)$ to consist of the members $A$ for which some $x\in A$ has the following property.

$$x\in B,\quad B\in G,\quad B\subseteq A\qquad\Longrightarrow\qquad T\subseteq B.$$

For nonempty $T$, the complement $G\setminus J_G(T)$ is exactly the union closure of the members that miss some point of $T$, provided that $G$ is union-closed. See [Frankl.joint_closed and Frankl.joint_minimal](lean/Frankl/Obstruction.lean).

[Frankl.Smallest.obstruction](lean/Frankl/Obstruction.lean) applies to any union-closed $G$ on the same type with $|G|=2r+1+n$, $0< r$, $2r+1<|F|$ and $d_G(x)\le r+n$ for every $x$. There exists an integer $0\le t< n$ with

$$|J_G(T_{r+t}(G))|\le t.$$

Indeed, if each of these sets has more than $t$ members, after $t$ deletions it still contains a member $A$. Take its witness $x$ and remove a minimal remaining subset of $A$ containing $x$. A union expressing that member would need a constituent containing $x$. Hence the remaining family is union-closed. This deletion hits every point of $T_{r+t}(G)$. After $n$ deletions, all degrees are at most $r$ in a family of $2r+1$ members, contrary to minimality. [Frankl.joint_trim](lean/Frankl/Obstruction.lean) gives this construction without an assumption about Frankl's conjecture.

## Constraints in every projection

Fix any used $i$. Erase $i$ and remove duplicate rows to get $G$. Write $P$ for the rows with both lifts in $F$, and $H$ for rows with only the lift omitting $i$. For $z\ne i$ the [counting identities](lean/Frankl/Projection.lean) are

$$|G|+|P|=|F|,\qquad d_G(z)+d_P(z)=d_F(z).$$

Write $m=|G|$ and $g=\max_z d_G(z)$. [Frankl.Smallest.cut](lean/Frankl/Cuts.lean) gives nonnegative integers $c< g$ and $t=c+g+1-m$ with the following simultaneous properties for $T=T_c(G)$.

* $|J_G(T)|\le t$.
* Every $w\in T$ is missing from some member of $P$.
* For every $z\in T$, and also every $z$ with $d_H(z)>t$, some $B\in P$ contains $z$ and misses some $w\in T$.

The proof takes $r=m-g-1$ and $n=2g+1-m$ in the deletion theorem. If every pair base through $z$ contains $T$, then every member of $H$ through $z$ contains $T$. To see this for $w\in T$, join the member to both lifts of a pair base missing $w$. The resulting base contains $z$ and hence $w$. The same argument applies to every smaller projected member containing $z$, since $H$ is a lower set in $G$. Thus these $d_H(z)$ members lie in $J_G(T)$. The [section counts](lean/Frankl/Sections.lean) show that if $z\in T$ and its column on $P$ lies inside the column of a maximum-degree point of $G$, then $d_H(z)>t$.

[Frankl.Smallest.incomparable](lean/Frankl/Cuts.lean) gives two points $y,z$ each of projected degree at least $m-g$ with incomparable columns on $P$. [Frankl.Smallest.pair_bound](lean/Frankl/Cuts.lean) recovers $|P|\ge5$, a bound of [Long, Lemma 4](https://hexagonmath.org/pdf/2612.01184v10#page=3).

## Excess at a fixed threshold

Set $E_r(G)=\sum_x\max(d_G(x)-r,0)$. [Frankl.trim](lean/Frankl/Deletion.lean) reaches maximum degree at most $r$ in at most $E_r(G)$ deletions, as in [Long, Corollary 3](https://hexagonmath.org/pdf/2612.01184v10#page=2). For $r>0$ and any union-closed $L\subseteq G$ with $|L|<|F|$, [Frankl.Smallest.incidence](lean/Frankl/Incidence.lean) gives

$$|G|+\sum_x\min(d_{G\setminus L}(x),\max(d_G(x)-r,0))\le 2r+E_r(G)+|G\setminus L|.$$

For a positive integer $r$, suppose $G$ is union-closed, contains the empty set and $|G|=2r+E_r(G)\le |F|$. For each $A\in G$, the members of $G$ contained in $A$ shatter $A\cap T_r(G)$. In fact any removable member contains at most one point of $T_r(G)$, so minimal subsets witnessing individual points can be joined in any combination. See [Frankl.Smallest.independent](lean/Frankl/Incidence.lean). [Frankl.Smallest.odd and Frankl.Smallest.tight](lean/Frankl/Incidence.lean) recover the odd size $2k+1$ and at least three points of degree $k$.

## A square identity for intervals

Take a nonempty finite list of pairs $a_i\subseteq b_i$ of subsets of a finite set $S$. Write $N$ for its length, $r_x$ and $s_x$ for the numbers of lower and upper endpoints omitting $x$. A point varies if $r_x>s_x$. Define the width $w_i=|b_i\setminus a_i|$. The width $w_{ij}$ of the pair obtained by taking unions of lower endpoints and of upper endpoints satisfies

$$\sum_{i,j} w_{ij}=\sum_{x\in S}(r_x^2-s_x^2),\qquad \sum_i w_i=\sum_{x\in S}(r_x-s_x).$$

[Frankl.square_width and Frankl.expansion](lean/Frankl/Growth.lean) count omissions on ordered pairs. If some width is positive and each varying point occurs in fewer than $N$ of the $2N$ endpoints, the first sum strictly exceeds $N$ times the second.

Suppose that each interval $[a_i,b_i]$ lies in a finite union-closed family $G$ of finite sets and has the largest possible width $d>0$ among all such intervals in $G$. Then some varying point belongs to at least $N$ endpoints. Indeed, the union of an arbitrary member of each of two intervals ranges over the entire interval $[a_i\cup a_j,b_i\cup b_j]$. Hence $w_{ij}\le d$ for all pairs. See [Frankl.interval_union and Frankl.maximal_intervals](lean/Frankl/Intervals.lean). Repetitions are allowed.

[Frankl.equal_width, Frankl.equal_omissions and Frankl.common_directions](lean/Frankl/Intervals.lean) give the equality conditions. Assume $w_i=d$ and $w_{ij}\le d$ for all indices, and assume every varying point occurs in at most $N$ endpoints. Each varying point then occurs in exactly $N$ endpoints and $w_{ij}=d$ for every pair. Under these same assumptions, if one upper endpoint contains all the others, the sets $b_i\setminus a_i$ coincide.

## Moving duplicate rows after projection

A **layer** of a union-closed family $F$ is an upward-closed subfamily relative to $F$. Give a finite indexed collection of layers $U_i$ equal weight per row occurrence. Write $N=\sum_i |U_i|$ and $D(y)=\sum_i d_{U_i}(y)$. If a counterexample exists on a fixed type, there is a union-closed family $F$ with nonempty ground and a collection of layers satisfying $2D(y)< N$ for every $y$, with the ground of $F$ as small as possible among all such choices on this type. The minimum ranges over finite index sets in any type in the same universe as the ambient type. See [Frankl.Counterexample.narrow](lean/Frankl/Layers.lean). This minimization is separate from the minimization of ordinary families above. It uses only the direction from a counterexample to a weighted one.

Fix a used point $x$, let $G$ be the projection of $F$ erasing $x$, and let $P_i$ be the pair bases within layer $U_i$. For each $i$ there is a layer $J_i$ of $G$ with $|J_i|=|P_i|$ such that $|J_i\setminus S|\le |P_i\setminus S|$ for every layer $S$ of $G$. See [Frankl.raise_layer](lean/Frankl/Raising.lean). By [Frankl.Raised.matching](lean/Frankl/Relocation.lean), for **any** such $J_i$ there is a bijection

$$f_i:P_i\setminus J_i\longrightarrow J_i\setminus P_i,\qquad A\subseteq f_i(A).$$

For every choice of such layers and bijections [Frankl.Narrow.transfer](lean/Frankl/Forcing.lean) gives some $y$ in the ground of $G$ for which

```math
N\le 2\left(D(y)+\sum_i|\{A\in P_i\setminus J_i:y\in f_i(A)\setminus A\}|\right).
```

At least one move contributes to this sum. For every moved $A$, put $B=f_i(A)$. Then $B\notin F$ and $`B\cup\{x\}\in U_i`$. There is a largest $C\in F$ contained in $B$. It belongs to $P_i$ and satisfies $A\subseteq C\subsetneq B$. For some $z\in B\setminus A$, every member of $F$ contained in $`B\cup\{x\}`$ and containing $z$ also contains $x$. See [Frankl.Layer.destination and Frankl.Relocation.forcing](lean/Frankl/Forcing.lean).

A form independent of the chosen bijections is [Frankl.Narrow.boundary](lean/Frankl/Boundary.lean). For every used $x$ there exists a single $y$ in the projected ground such that for **every** collection of layers $S_i$ of $G$,

```math
N\le 2\left(D(y)+\sum_i\left(|\{A\in P_i\setminus S_i:y\notin A\}|+d_{S_i\setminus P_i}(y)\right)\right).
```

The first term in each summand counts possible starting rows outside the cut, the second counts possible destinations inside. Any move gaining $y$ must use at least one of the two, since $S_i$ is upward-closed.

### Argument

One can raise each $P_i$ by moving a row to any empty position above it until the sum of row sizes is maximal. The number of rows outside any layer never increases. For Hall's condition on the unmatched rows, use as $S$ the upward closure of an arbitrary subset of those rows and cancel the rows common to $P_i$ and $J_i$ inside $S$. The projected copy of $U_i$ is already a layer of $G$ by union closure. Use that copy and $J_i$ as two new layers. Their sizes sum to $|U_i|$. The ground has decreased, so the new layers have a point of frequency at least half. The matching counts exactly how many occurrences of that point were gained. To obtain the local implication, take any point of $B\setminus C$. A row through it contained in $B$ would contradict maximality of $C$.

## Implications across arbitrary projections

Work on a finite ground $S=\bigcup F$. Write $`F|_W=\{A\cap W:A\in F\}`$. Draw an arrow $z\to x$ in $F$ if there are $M\subseteq R$ in $F$ such that $z\in R\setminus M$, $x\in M$, and

$$D\in F,\quad D\subseteq R,\quad z\in D\qquad\Longrightarrow\qquad x\in D.$$

Thus the implication holds below $R$ and $M$ disproves the reverse there. The context $R$ can depend on the arrow. [Frankl.StrictArrow.lift](lean/Frankl/Collision.lean) says that every arrow of $F|_W$ is an arrow of $F$ when $F$ is union-closed.

[Frankl.Layered.obstruction](lean/Frankl/Arrows.lean) gives a necessary condition on the **original** family $F$ with a layer distribution satisfying $2D(y)< N$ everywhere, including the uniform case. There is a nonempty $B\subseteq S$ with both properties below.

* Every member of $F$ meeting $B$ contains at least three points of $B$.
* Any two points in $B$ are joined in both directions by directed paths in the arrow graph of $F|_B$. A path of length zero is allowed. In particular every nonempty proper subset of $B$ has an arrow in $F$ from it into the rest of $B$.

[Frankl.ClosedBlock.frequent](lean/Frankl/ClosedBlock.lean) also locates a frequent point. Let $\varnothing\ne W\subseteq S$ have no arrow of $F$ from $W$ to $S\setminus W$. Suppose that for each nonempty $B\subseteq W$ whose induced arrow graph in $F$ is strongly connected there is an $R\in F$ with $1\le |R\cap B|\le 2$. Then some point **in $W$** belongs to at least half the members of $F$. [Frankl.ClosedBlock.alternative](lean/Frankl/ClosedBlock.lean) gives the corresponding alternative for an arbitrary collection of layers. For the hypothesis one can take $W=S$ or a terminal strongly connected component. The arrow condition can be checked using paths inside $B$, or by testing for an outgoing arrow at each nonempty proper cut of $B$.

### Counting lost lifts

[Frankl.Layered.minimal_trace](lean/Frankl/MinimalTrace.lean) selects a nonempty trace supporting a layer distribution with all points below half such that no proper trace supports any such distribution. The layers on the selected trace may be different from the original layers. Write $F$ for this selected family and $U_i$ for its layers. The same minimality holds in the minimum-ground formulation above. Fix $\varnothing\ne W\subsetneq S$, set $H=F|_W$ and let $m_i(A)$ count the rows of $U_i$ with trace $A$.

[Frankl.TraceMinimal.retained](lean/Frankl/Retention.lean) gives one $y\in W$ such that the following holds for **every** collection of subfamilies $K_i\subseteq U_i$. Suppose that for all $A\subseteq B$ in $H$ and all $i$, the number of lifts of $A$ in $K_i$ is at most $m_i(B)$. Then

```math
\sum_i|\{L\in K_i:y\notin L\}|\le D(y).
```

Here is a specific choice of $K_i$. Say that $L\in U_i$ is counted if there are $M,R\in F$ satisfying the following conditions.

* $L\subsetneq M\subseteq R$ and $M\cap W=L\cap W$.
* $R$ is inclusion-minimal among the members of $F$ containing $L$ with trace $R\cap W$.
* For every $x\in M\setminus L$ we have $x\notin W$, and some $z\in (R\cap W)\setminus L$ implies $x$ below $R$ and has an arrow to $x$ in $F$.

Retain the uncounted rows. Write $b_W(y)$ for the number of counted occurrences missing $y$, counting each $(i,L)$ at most once regardless of how many choices of $M,R,x,z$ it admits. By [Frankl.Layer.retention and Frankl.TraceMinimal.overlaps](lean/Frankl/Overlap.lean), these subfamilies meet the lift bound, and for some $y\in W$,

$$N-2D(y)\le b_W(y).$$

### Argument for the count

For each lift $L$ of $A$ choose a minimal extension $R$ with trace $B$. One exists by adjoining any lift of $B$. If more retained rows lift $A$ than all rows lifting $B$, two retained lifts have the same chosen extension. Take one of them for $L$ and their union for $M$, choosing $L$ so that $L\subsetneq M$. For any $x\in M\setminus L$, take the largest member of $F$ inside $R$ missing $x$. This member contains $L$. It cannot have trace $B$, by minimality of $R$. A missing point of $B$ therefore implies $x$ below $R$, with $M$ witnessing strictness. This would count $L$. See [Frankl.lift_collision, Frankl.FirstLift.forces and Frankl.lift_drop](lean/Frankl/Collision.lean).

To prove the assertion for all $K_i$, take at each integer $t$ from $0$ to $|F|-1$ the layer of rows $A\in H$ such that $m_i(B)>t$ for every $B\in H$ containing $A$. At each $A$ the number of these layers containing it lies between the numbers of lifts in $K_i$ and $U_i$. Minimality gives a point $y$ at least half frequent in this one collection of layers on $H$. Its omissions bound the omissions in $K_i$ from above and its occurrences are bounded by those in $U_i$. The [level counts](lean/Frankl/Fibres.lean) give the displayed inequality. A strict deficit forces a counted occurrence and hence an outgoing arrow at every cut. A one- or two-point member would also contradict the deficit by adjoining it to each row disjoint from it in each layer. Finally, if $W$ has no outgoing arrow, [Frankl.ClosedBlock.level and Frankl.ClosedBlock.project](lean/Frankl/ClosedBlock.lean) show that the full projected multiplicities give layers on $H$ preserving the total mass and each count in $W$.

## Large balanced subfamilies

For a finite family $G$ of finite sets, call $B\subseteq G$ balanced on the ground of $G$ if

$$2d_B(x)=|B|\qquad\text{for every }x\in\bigcup G.$$

There is no closure assumption on $B$. Here the universe of ambient types is fixed, and the ambient type within that universe can vary.

[Frankl.conjecture_iff_balanced](lean/Frankl/BalancedPowers.lean) gives an equivalence. Frankl's conjecture fails if and only if there are positive integers $k,c$ such that for every natural number $n$ there is a union-closed family $G$ of at least $n$ distinct finite sets, with nonempty ground, containing such a balanced $B$, and satisfying

$$|G|\le c|B|,\qquad 2k d_G(x)+|G|\le k|G|\quad\text{for all }x.$$

In particular the relative deficit from one half is at least $1/(2k)$ at every point and the fraction occupied by the balanced family is at least $1/c$. The two constants are fixed before $n$ is chosen. See the [definitions](lean/Frankl/Balanced.lean) and [Frankl.Counterexample.sequence](lean/Frankl/BalancedPowers.lean).

[Frankl.conjecture_iff_dense](lean/Frankl/BalancedPowers.lean) gives a second equivalence. Fix **any** natural number $e$. It suffices to prove the half-frequency conclusion for every union-closed $G$ of finite sets with nonempty ground containing a balanced subfamily $B$ as above with

$$|G|^e\le |B|^{e+1}.$$

Indeed choose $n=c^{e+1}$ in the first equivalence. Then $c^e\le |B|$. In the other direction the full conjecture applies to each such $G$. No conjecture about the distribution outside $B$ enters the reduction.

### Construction with two auxiliary blocks

Take a finite counterexample $F$, adjoining the empty set if needed. Write $m=|F|$ and $d_x=d_F(x)$. The inequality $2m d_x+m\le m^2$ follows by integrality. The same relative bound holds in the [Cartesian powers](lean/Frankl/Copies.lean) $F^N$ on disjoint coordinates. Each row has two identical copies of every point in the following encoding. Put $r=m!$ and choose

```math
a_x=r\,\frac{m-2d_x}{m-d_x}\in\{0,\ldots,r\}.
```

The ratios are unchanged in every positive power. Index the modifications by $(j,b)$ for $0\le j< r$ and $`b\in\{0,1\}`$. In each factor force copy $b$ of $x$ to be present if $j< a_x$. On the separate label set $`\{0,\ldots,r\}`$ add $`\{j\}`$ for one value of $b$ and its complement for the other. The [labels](lean/Frankl/Labels.lean) distinguish the modifications. Copy $1-b$ recovers the original row, giving [injectivity](lean/Frankl/Encoding.lean). Each label occurs half the time. For a fixed copy of a point in one factor, the number of occurrences among the $2r m^N$ encoded rows is

$$m^{N-1}\big(2r d_x+a_x(m-d_x)\big)=r m^N.$$

Write $A$ for the duplicated rows with no label, $B_0$ for the encoded rows, and $H$ for all rows of $A$ with the additions from an arbitrary subset of the $2r$ modifications. Then $A\subseteq H$, $B_0\subseteq H$, both $A$ and $H$ are union-closed and $|H|\le 2^{2r}|A|$. The [cover theorem](lean/Frankl/Envelope.lean) gives the balance of $B_0$ on the whole ground of $H$.

Choose another power $T$ of $F$ of size at least $8m\cdot 2^{2r}$, independently of $N$. Put $V=\bigcup T$ and let $`P=(\{V\}\times T)\cup(T\times\{V\})`$. Work with [products on disjoint coordinates](lean/Frankl/Products.lean). Define

```math
G=(A\times T\times T)\cup(H\times P),\qquad B=B_0\times\{(V,\varnothing),(\varnothing,V)\}.
```

The [two auxiliary blocks](lean/Frankl/Frame.lean) keep $G$ union-closed since $P$ absorbs union with $T\times T$. They extend exact balance to every coordinate. The extra part has size at most $2|H||T|\le |A||T|^2/(4m)$. Even if every extra row contains a particular point, the enlarged family still satisfies the required deficit inequality with $k=2m$. [Frankl.BalancedCover.construct](lean/Frankl/BalancedCover.lean) gives $|G|\le |T|^2|B|$. The size $|G|\ge m^N$ is unbounded while $T$ stays fixed.

This uses product and masking ideas also present in [Peng, Appendix E](https://hexagonmath.org/pdf/2612.00255v1#page=22) and [Long, Section 2](https://hexagonmath.org/pdf/2612.01607v1#page=2). Here exact balance is required on a subfamily of distinct rows whose relative size stays bounded below. The surrounding union-closed family retains the strict deficit.

## Binary words and cube faces

[Frankl.conjecture_iff_cube](lean/Frankl/CubeBound.lean) is an equivalence with the following statement for finite binary codes. Let $S$ be a nonempty finite set, $I$ a finite coordinate set and $f$ any map assigning to each $x\in S$ a distinct subset $f(x)\subseteq I$. Form the family

```math
\mathcal D=\{\varnothing\}\cup\big\{\{x\in S:P\subseteq f(x)\subseteq Q\}:P,Q\subseteq I\big\}.
```

Some $x\in S$ belongs to **at most half** the members of $\mathcal D$. Coincident subsets of $S$ count just once. The empty subset counts once even for the zero-dimensional cube. Both ambient types are in the universe of the locked conjecture. The [definitions and forward implication](lean/Frankl/CubeFaces.lean) use the ordinary order interval. An intersection of traces is again a trace or empty, so their complements in $S$ are union-closed.

### Passage from a counterexample to a code

Take a smallest finite counterexample and adjoin the empty set, obtaining $F$ of size $m$ on $V$. Each used point originally had a pair of rows differing exactly there, so the incidence columns remain distinct. Take $n>0$ blocks. On $S=[n]\times V$ use the coordinate set $I=[n]\times F$ with the code

```math
f(i,x)=\{(i,A):A\in F,\ x\in A\}.
```

Let $E$ be the family of complements of distinct face traces in $S$, including the complement of the empty trace. All $m^n$ rows of $F^n$ occur in $E$. For the row with sections $A_i$, take $P=\varnothing$ and exclude exactly the coordinates $(i,A_i)$ from $Q$. Conversely if $P=\varnothing$, the complement has in section $i$ the union of the rows $A$ for which $(i,A)\notin Q$. The empty union is allowed. See [Frankl.face_zero and Frankl.copies_subset_excluded](lean/Frankl/BlockCode.lean).

A nonempty $P$ restricts the trace to a single block or makes it empty. Hence [Frankl.excluded_bound](lean/Frankl/CubeBound.lean) gives

$$|E\setminus F^n|\le n2^{|V|}.$$

Choose $n$ so that $4mn2^{|V|}\le m^n$. The deficit in $F^n$ then survives these extra rows by [Frankl.Margin.enlarge](lean/Frankl/BalancedCover.lean). [Frankl.Counterexample.cubical](lean/Frankl/CubeBound.lean) proves the resulting margin. Now every point is in strictly more than half of $\mathcal D$, contradicting the cube statement.

## Projection entropy and distinct intersections

Define $`D\wedge Z=\{A\cap R:A\in D,\ R\in Z\}`$. Write $A$ for a uniform row of $D$ and $R$ for a uniform row of $Z$. For entropy use the distribution of the projected row, with each preimage carrying its original mass. The formulas use bits. [The Lean definitions](lean/Frankl/ProjectionBound.lean) use natural logarithms throughout, with the corresponding factors of $\log 2$.

[Frankl.projection_bound](lean/Frankl/ProjectionEntropy.lean) assumes nonempty finite families $D,Z$ of finite sets, $D$ closed under intersections, and
$2d_Z(i)\ge |Z|$ for each $i\in(\bigcup D)\setminus W$. Here $W$ is any finite set of coordinates. It gives

$$\log_2 |D\wedge Z|\ \ge\ \tfrac12\log_2 |D|+\mathbb E|A\cap W|+H(R\cap W)-|W|.$$

There is no closure assumption on $Z$. Full cubes with $D=Z$ on the same ground attain equality for every $W$ inside the ground.

[Frankl.union_entropy](lean/Frankl/UnionEntropy.lean) applies this to complements. Suppose $F$ is union-closed, $\varnothing\ne G\subseteq F$, $W\subseteq\bigcup F$, and $2d_G(i)\le |G|$ for every $i\in(\bigcup F)\setminus W$. For $X$ uniform on $F$ and $Y$ uniform on $G$,

$$H(Y\cap W)\ \le\ \tfrac12\log_2 |F|+\mathbb E|X\cap W|.$$

In [Frankl.Counterexample.entropy](lean/Frankl/UnionEntropy.lean) take $G=F$ in any counterexample. Every $W$ inside the ground then satisfies this inequality.

### Counting distinct intersections

Write $`S(J)=\{U:U\subseteq A\text{ for some }A\in J\}`$. To compress a family in one coordinate, erase the coordinate from each row if the smaller row is absent. This preserves cardinality and preserves intersection closure when present. Compressing one argument of $\wedge$ cannot increase the size of the result, by [Frankl.Squeeze.contract](lean/Frankl/Squeeze.lean). If $J,K$ consist of subsets of $W$, compress $K$ on all of $W$ to a downset $K'$. Every member of $S(J)\cap K'$ occurs in $J\wedge K'$. The Harris–Kleitman inequality for these two downsets gives [Frankl.shadow_projection](lean/Frankl/Shadow.lean),

```math
|J\wedge K|\ \ge\ |S(J)|\,|K|/2^{|W|}.
```

Now put $T=(\bigcup D)\setminus W$ and compress $D$ on $T$ only. This preserves the distribution on $W$. Write $D'$ for the result. For $b\subseteq T$ put

```math
J_b=\{a\subseteq W:b\cup a\in D'\},\qquad p_b=|J_b|,\qquad s_b=|S(J_b)|.
```

These are [intersection-closed sections](lean/Frankl/Cells.lean) decreasing under inclusion of $b$. Write $m=|D|$ and $L(R)=\sum_{b\subseteq T\cap R}s_b$. For a fixed $b$, intersect $J_b$ with the projections onto $W$ of all $R\in Z$ containing $b$. These intersections stay in section $b$ of $D'\wedge Z$. The preceding inequality, summed over $b$, proves [Frankl.masks_count](lean/Frankl/MaskCount.lean),

```math
\sum_{R\in Z}\frac{L(R)}{\#\{Q\in Z:Q\cap W=R\cap W\}}\ \le\ 2^{|W|}|D'\wedge Z|.
```

The reciprocal multiplicity counts each projected mask at most once in each section. Taking logarithms by [the log-sum inequality](lean/Frankl/LogSums.lean) yields

$$\mathbb E\log_2 L(R)+H(R\cap W)\ \le\ |W|+\log_2|D'\wedge Z|.$$

### The lower bound

[Frankl.weighted_projection](lean/Frankl/MaskWeights.lean) gives, with $B$ distributed as $p_b/m$,

$$\mathbb E\log_2 L(R)\ \ge\ \mathbb E\log_2 s_B+\tfrac12 H(B).$$

Split at a coordinate of $T$. When present in $R$, the sum of the two branches contributes at least their weighted average log plus the binary entropy of the branch probabilities. When absent, only the lower branch is available, and it dominates the upper one. The coordinate is present at least half the time. Iteration gives the displayed inequality, including zero-mass sections.

For each nonempty intersection-closed family $J$, [Frankl.relative_average](lean/Frankl/RelativeAverage.lean) proves

$$\log_2 |S(J)|\ \ge\ \tfrac12\log_2 |J|+\frac1{|J|}\sum_{a\in J}|a|.$$

Compress $J$ to a downset. The image $f(a)$ of each row lies below $a$. It lies below an original row $c$ only if $a\subseteq c$, since intersection with $c$ preserves each intermediate family. Hence the intervals $[f(a),a]$ are pairwise disjoint inside $S(J)$. The [average size in the downset](lean/Frankl/LowerAverage.lean) is at most $\tfrac12\log_2|J|$ by splitting at one coordinate. Apply log-sum to the interval sizes. This uses Reimer's compression method as surveyed by [Bruhn and Schaudt, pp. 23–24](https://arxiv.org/pdf/1309.3297#page=23). Compare the mark intervals in [Long, Lemma 4](https://hexagonmath.org/pdf/2612.01607v1#page=4).

Apply this to $J_B$ and average. Since $H(B)+\mathbb E\log_2 p_B=\log_2 m$, the lower bound becomes $\mathbb E|A\cap W|+\tfrac12\log_2 m$. The upper bound and compression give the claim.

## A determinant bound on inclusion intervals

Let $D$ be a finite intersection-closed family of finite sets, $m=|D|$, and $`k_Y=|\{X\in D:X\subseteq Y\}|`$. Use the Möbius function $\mu$ of $D$ ordered by inclusion. For arbitrary positive real weights $w$ on $D$ put

$$M_w(Y,Z)=\sum_{X\in D:\ X\cap Y=Z} w(X),\qquad C_w(Y)=\sum_{Z\in D:\ Z\subseteq Y}\frac{\mu(Z,Y)^2}{M_w(Y,Z)}.$$

The term for $Z\subseteq Y$ has positive denominator since $X=Z$ is available. The [Lean definitions](lean/Frankl/MeetBounds.lean) sum over all $Z$ using zero for the other terms. [Frankl.meet_bound](lean/Frankl/MeetCost.lean) gives

$$\prod_{Y\in D} w(Y) C_w(Y)\le 1.$$

With unit weights, write $C_1$ for $C_w$. [Frankl.Counterexample.moebius](lean/Frankl/MoebiusGap.lean) applies to $D$ consisting of the complements in $\bigcup F$ of the rows of a counterexample $F$. Together with [Frankl.moebius_product](lean/Frankl/Cancellation.lean), [Frankl.meet_product](lean/Frankl/MoebiusGap.lean) and [Frankl.principal_product](lean/Frankl/MoebiusGap.lean), it gives

$$\prod_{Y\in D}\left(\sum_{Z\subseteq Y,\ Z\in D}|\mu(Z,Y)|\right)^2
 \le \prod_{Y\in D}m C_1(Y)\le m^m
 < m^{m+1}\le\prod_{Y\in D} k_Y^2.$$

The same inequalities hold if $m>1$ and every point used in $D$ occurs in strictly more than half of $D$. In particular, some $Y$ satisfies both $m C_1(Y)< k_Y^2$ and $\sum_Z|\mu(Z,Y)|< k_Y$. Thus some interval with distinct endpoints has zero integer Möbius value. See [Frankl.MoebiusGap.defect and Frankl.MoebiusGap.cancellation](lean/Frankl/Cancellation.lean). The second inequality at this $Y$ requires the number of zeros below $Y$ to exceed the sum of $|\mu(Z,Y)|-1$ over the nonzero terms below $Y$.

### Why the two products differ

The [determinant identity](lean/Frankl/MeetMatrix.lean) is the finite-set case of [Mattila and Haukkanen, Theorem 5.1](https://arxiv.org/pdf/1110.4954#page=8). For functions $f_Y$ on $D$, the matrix with entry $f_Y(X\cap Y)$ in row $Y$ and column $X$ has determinant

$$\prod_{Y\in D}\sum_{Z\in D} f_Y(Z)\mu(Z,Y).$$

Indeed, expand each $f_Y$ in the basis of indicators of principal upper sets. The coefficient matrix restricted to indices below the row is triangular. The remaining incidence matrix has determinant one.

Take $f_Y(Z)=\mu(Z,Y)/M_w(Y,Z)$ on the lower interval and zero elsewhere. Multiply column $X$ by $\sqrt{w(X)}$. Grouping the squared entries in a row by $X\cap Y$ gives exactly $C_w(Y)$ for its squared norm. The determinant squared equals $\prod_Y w(Y)C_w(Y)^2$. Apply [Hadamard's inequality](lean/Frankl/RowNorms.lean) and cancel the positive product of the $C_w(Y)$. Cauchy–Schwarz gives the leftmost inequality.

For the other end, [Frankl.principal_size](lean/Frankl/PrincipalSize.lean) applies to any nonempty family $D$ stable under intersection with each member of another family $G$. If each point of $\bigcup D$ occurs in at least $a$ members of $G$, then

```math
a\log |D|\le\sum_{Y\in G}\log |\{X\in D:X\subseteq Y\}|.
```

Compress $D$ into a downset. The test $X\subseteq Y$ is invariant under compression for each such mask $Y$. Apply [Frankl.weighted_projection_rate](lean/Frankl/MaskWeights.lean) with both tables equal to the indicator of the compressed family. For the counterexample take $G=D$ and $a=(m+1)/2$.

The product gap alone does not distinguish counterexamples. On the chain $`\varnothing,\{a\},\{a,b\}`$ the values of $C_1$ are $1/3,3/2,2$. Hence $\prod_Y m C_1(Y)=27<36=\prod_Y k_Y^2$, yet $b$ occurs in just one member.

## A smallest tight family and its two sections

Here the minimization changes. As in [Long, p. 1](https://hexagonmath.org/pdf/2612.06957v1#page=1), call a family tight if all degrees are at most half its size and it is union-closed. We require a nonempty family and allow $`\{\varnothing\}`$. A [block cube](lean/Frankl/BlockCube.lean) contains the empty set, is balanced on its ground, and has $r$ disjoint nonempty members covering the ground and exactly $2^r$ members in total. In a union-closed family these are exactly the unions of subcollections of the $r$ blocks. Repeated columns are allowed.

[Frankl.Counterexample.tight_witness](lean/Frankl/MinimalTight.lean) shows that a counterexample gives a **strictly smaller** tight family $F$ of minimum cardinality among tight families which are not block cubes on the same ambient type. [Frankl.MinimalTight.half](lean/Frankl/MinimalTight.lean) shows that such an $F$ has a point of degree exactly $|F|/2$. In particular $|F|=2a$ is even. For if all degrees were strictly below half, deleting a minimum-size row would give a smaller tight family missing the empty set.

For **each** such point $x$, put $`G=\{A\in F:x\notin A\}`$ and $`U=\{A\in F:x\in A\}`$. By [Frankl.MinimalTight.signs](lean/Frankl/SectionSigns.lean) there are distinct points $i,j$, both different from $x$, with

$$d_G(i)>a/2,\qquad d_U(j)>a/2.$$

Consequently $d_U(i)< a/2$ and $d_G(j)< a/2$. With a uniform row of $F$, the covariances of the bit at $x$ with the bits at $i,j$ have opposite signs. The Lean upper section retains $x$. Erasing it is injective there and preserves the other degrees.

### Disjoint blocks in one section

More generally take any [partition](lean/Frankl/EqualSections.lean) of $F$ into union-closed $G,U$ of equal size such that $A\cup B\in U$ for $A\in U$ and $B\in G$. [Frankl.MinimalTight.intersects](lean/Frankl/SectionCube.lean) shows that each row of $U$ meets $\bigcup G$. Otherwise joining the disjoint row to $G$ gives all of $U$, and $G$ is tight. By minimality $G$ is a block cube, so adjoining one further block would give a block cube for $F$.

[Frankl.MinimalTight.upper_large](lean/Frankl/SectionSigns.lean) applies whenever $W\supseteq\bigcup G$ and the rows of $U$ all agree outside $W$. Some point of $W$ has degree above $a/2$ in $U$. Indeed, projection onto $W$ preserves cardinality. A tight projection would contain the empty set by minimality, contrary to the intersection requirement. For the split at $x$ take $`W=(\bigcup F)\setminus\{x\}`$.

[Frankl.MinimalTight.base_large](lean/Frankl/SectionSigns.lean) gives the point of $G$ above $a/2$. If $G$ were tight it would be a block cube by minimality. Then $U$ is closed under adjoining each of its $r$ disjoint blocks and every point of the blocks occurs in at most half of $U$. The following size bound forces all of $U$ to agree outside the blocks, contradicting the preceding result with $W=\bigcup G$.

In fact let $T$ be any $r$ pairwise disjoint nonempty blocks and let $U$ be any nonempty family closed under adjoining each of them. Assume $2d_U(i)\le |U|$ for each $i\in\bigcup T$. [Frankl.Blocks.exterior and Frankl.Blocks.fixed](lean/Frankl/BlockSize.lean) show that some choice of the exterior $A\setminus\bigcup T$ occurs at least $2^r$ times in $U$. If $|U|\le 2^r$ it is constant.

To see this, encode each $A$ by the [set of nonempty missing parts](lean/Frankl/MissingParts.lean) $C\setminus A$ of the blocks $C\in T$. Their average number is at least $r/2$, by picking one point per block. Choose a nonempty exterior class with average at least this large. Within the class the encoding is injective, and the encodings form a downset since adjoining a block deletes just its missing part. The average in a downset of size $b$ is at most $(\log_2 b)/2$.

### Forced growth and traces

For the same partition let $P\subseteq G$ consist of all $A$ such that

$$\forall R\in U\ \exists B\in G,\qquad A\subsetneq B\subseteq A\cup R.$$

[Frankl.growth_matching and Frankl.growth_degree](lean/Frankl/GrowthRows.lean) give $d_G(i)\le d_U(i)+d_P(i)$ for every $i$. They need only union closure of $G$ and absorption by $U$. For $A\notin P$ in $G$ choose a row $R$ failing the test. Then $A$ is the largest member of $G$ inside $A\cup R$. Thus these choices inject $G\setminus P$ into $U$, preserving each occurrence. By [Frankl.MinimalTight.growth](lean/Frankl/GrowthRows.lean) some $i$ satisfies

$$0<2d_G(i)-a\le d_P(i).$$

For every $A\in P$, [Frankl.EqualSections.witness](lean/Frankl/PairedTraces.lean) gives a set $W\subseteq(\bigcup G)\setminus A$ with $|W|\ge 2$ meeting every row of $U$. For **each** nonempty $B\subseteq W$ there are $L\in G$ and $R\in U$ with

$$A\subseteq L\subseteq R,\qquad W\cap L=W\cap R=B.$$

Take an inclusion-minimal set outside $A$ hitting all strict extensions in $G$. Forced growth makes it hit all of $U$. Shrink it to an inclusion-minimal set $W$ hitting $U$. [Frankl.ForcesGrowth.private_hits](lean/Frankl/PrivatePoints.lean) supplies a singleton trace for each point of $W$ in both $U$ and the strict extensions in $G$. A singleton hitting set for $U$ in $\bigcup G$ would have degree greater than $a$ in $F$. Unions give the paired rows. In the split at $x$, the traces on $`W\cup\{x\}`$ therefore omit precisely $`\{x\}`$, even when restricted to rows containing $A$. [Frankl.MinimalTight.traces](lean/Frankl/PairedTraces.lean) lets us take $A$ through a point above half in $G$.

I have not excluded these equal sections. The two opposite degree imbalances and the missing singleton trace are simultaneous requirements.

### Simultaneous compression of the sections

For an equal partition as above put $V=\bigcup F$, $`D=\{V\setminus A:A\in G\}`$ and $`E=\{V\setminus R:R\in U\}`$. Write $G_i$ for the rows of $G$ through $i$ and $N_i(K)$ for the number of $T\in K$ disjoint from at least one row of $G_i$.

[Frankl.EqualSections.comparison](lean/Frankl/SectionMarks.lean) gives, for $i\in V$, any compression $K$ of $D$ and any compression $J$ of $E$,

$$d_G(i)+N_i(J\setminus K)\le d_U(i)+N_i(K\setminus J).$$

Indeed $N_i(K)=d_G(i)$ and $N_i(J)\le d_U(i)$. For the latter, a compressed row contained in some $V\setminus A$ with $A\in G_i$ comes from an original row of $E$ also contained in $V\setminus A$. This follows from preservation under intersection with $V\setminus A$. For $K$ one has the converse by taking the original row itself as the containing mask. Subtract the common count. See [Frankl.Squeeze.seen_eq, Frankl.Squeeze.seen_le and Frankl.Squeeze.seen_gap](lean/Frankl/MarkedRows.lean).

Now use the **same list of coordinates**, containing every member of $V$, for both compressions. The [sweep](lean/Frankl/MarkedRows.lean) processes the list from right to left. Repetitions are allowed. For every $M\in E$ and $T\in K$ one has $M\cap T\in J$, by induction on the list. Hence each $T\in K\setminus J$ meets every row of $U$. Each member of $K$ is shattered by $G$ and each member of $J$ is shattered by $U$. Indeed the compressed families are downsets, one compression cannot create a shattered set, and complementation in $V$ preserves shattering.

[Frankl.EqualSections.opposite](lean/Frankl/SectionMarks.lean) applies for every $i\in\bigcup G$ with $d_G(i)>d_U(i)$. For every such list both of the following sets exist.

* Some $T\in K\setminus J$ is shattered by $G$, meets every row of $U$ and misses at least one row of $G_i$.
* Some $S\in J\setminus K$ is shattered by $U$, misses at least one row of $U$ and meets every row of $G_i$.

The strict inequality $N_i(J\setminus K)< N_i(K\setminus J)$ gives both witnesses since $|K|=|J|$. Neither witness has to be the same for different orders.

## A quadratic form on subfamilies

Take a finite union-closed family $F$ of finite sets, $m=|F|$. The blocks $\mathcal B$ are **all** its nonempty union-closed subfamilies. Assign a nonnegative real weight $w_A$ to each block, with

```math
\sum_{A\in\mathcal B:\,a\in A}w_A=1\quad(a\in F).
```

The blocks can overlap. Then $\sum_A|A|w_A=m$ and $\sum_Aw_A d_A(i)=d_F(i)$ for every point $i$, by [Frankl.Mixture.Represents.total and Frankl.Mixture.Represents.degree](lean/Frankl/MixtureMass.lean). The Lean definition bounds all coefficients by one, automatic on blocks by these row equations. Coefficients outside $\mathcal B$ never enter the sums and can be set to zero.

For $`A\vee B=\{a\cup b:a\in A,\ b\in B\}`$, define

$$K(A,B)=|A||B|\left(2\log |A\vee B|-\log |A|-\log|B|\right),\qquad Q(v,w)=\sum_{A,B\in\mathcal B} v_A w_B K(A,B).$$

The [definitions](lean/Frankl/UnionForm.lean) use natural logs. The matrix is symmetric with zero diagonal. For $w$ satisfying the row equations, $Q(w,w)/(2m^2)$ is the expected log size of the product of two independent blocks minus the expected log size of a single block, each sampled with probability $|A|w_A/m$.

### A negative minimum and its variations

[Frankl.Mixture.negative_minimum](lean/Frankl/SplitCost.lean) shows that the minimum of $Q(w,w)$ is negative whenever any used point occurs in fewer than half of $F$. For that point let $G$ omit it and $H$ contain it, giving $0<|H|<|G|$. Put weight one on both blocks and zero elsewhere. Since $G\vee H\subseteq H$, the cost $2K(G,H)$ is negative. This is the two-fibre mechanism of [Long, Lemmas 2 and 3 and Proposition 4](https://hexagonmath.org/pdf/2612.06645v2#page=2). The minimization here fixes the multiplicity of each row. Compactness gives a minimizer.

Fix any minimizing $w$. Put $R(A)=\sum_B w_BK(A,B)$. For every feasible $v$ one has $Q(w,w)\le Q(v,w)$. More generally, if $w+tu$ is feasible for every sufficiently small positive $t$, then $Q(u,w)\ge0$, with strict inequality if $Q(u,u)<0$. Expand the quadratic along the segment. See [Frankl.Mixture.expansion](lean/Frankl/FormAlgebra.lean) and [Frankl.Mixture.Minimum.first, second, strict and linear](lean/Frankl/FirstVariation.lean).

Suppose $D$ is a block with $w_D>0$ and $D=G\sqcup H$ with both pieces nonempty and union-closed. Then

$$R(D)\le R(G)+R(H).$$

[Frankl.Mixture.Minimum.split](lean/Frankl/SplitVariation.lean) uses $u=e_G+e_H-e_D$. If additionally $|H|<|G|$ and $G\vee H\subseteq H$, then [Frankl.Mixture.Minimum.split_strict and exclusion](lean/Frankl/SplitExclusion.lean) give

$$R(D)< R(G)+R(H),\qquad w_G=0\ \text{or}\ w_H=0.$$

Indeed if both weights were positive the reverse variation would also be feasible. To see the strict sign, write $g=|G|,\ h=|H|,\ c=|G\vee H|$. We have $|G\vee D|=g+c$ and $H\vee D=H$. Thus $Q(u,u)/2=K(G,H)-K(G,D)-K(H,D)$ is at most

$$h^2\log\frac{g+h}{h}-g^2\log\frac{g+h}{g}<0.$$

For the upper bound use $h\log(c/h)\le (g+h)\log((g+c)/(g+h))$ by concavity. Strict negativity follows from $\log(g/h)< g/h-1$ and $\log((g+h)/g)\ge h/(g+h)$. See [Frankl.Mixture.log_mix, log_imbalance and log_curvature](lean/Frankl/LogCurvature.lean).

### The mass of blocks using a point

Call $i$ variable if $0< d_D(i)<|D|$ for at least one positive-weight block $D$. [Frankl.Mixture.obstruction](lean/Frankl/ActiveMass.lean) shows that for a counterexample a negative minimizer exists, some point is variable and **every** variable point satisfies

$$d_F(i)< m/2<\sum_{B\in\mathcal B:\ i\in\bigcup B} |B|w_B.$$

For any minimizer the right inequality holds for every variable point, by [Frankl.Mixture.Minimum.upper](lean/Frankl/ActiveMass.lean). A negative value needs some pair of positive-weight blocks with negative interaction. Both cannot be singletons. Any block with two distinct members has a variable point.

For the right inequality, split $D$ at $i$ into its omitting and containing sections $G,H$. Write $g,h$ for their sizes and $T=(g+h)\log(g+h)-g\log g-h\log h>0$. For a block $B$ put

$$J(B)=K(B,G)+K(B,H)-K(B,D).$$

The two smaller products are contained in $B\vee D$, so $J(B)\le |B|T$. This is strict when $B=D$ because $D\vee H=H$ has fewer rows than $D\vee D=D$. If $B$ omits $i$ throughout, the products are disjoint and the log-sum inequality gives $J(B)\le -|B|T$. See [Frankl.Mixture.Slice.separated](lean/Frankl/ProductSlices.lean), [Frankl.Mixture.Slice.absorbs](lean/Frankl/SplitCost.lean) and [Frankl.Mixture.Slice.bound and self](lean/Frankl/ProductGain.lean). Now $0\le \sum_B w_BJ(B)$ by the first variation. The strict comparison at $D$ gives the result.

The occurrence count in the left inequality weights only rows through $i$ within each block. I have not ruled out a minimizer that satisfies both inequalities.

## Simultaneous refinements of a trace

For a nonempty union-closed family $F$ of $m$ finite sets write $V=\bigcup F$. Fix $W\subseteq V$. The fibre containing $A$ is $`D_A=\{B\in F:B\cap W=A\cap W\}`$. Independent uniform rows of $F$ give probability $|D|/m$ to a fibre $D$. Use natural logarithms. Put

$$L(W)=\sum_{A\in F}\log|D_A|,\quad M(W)=\sum_{A,B\in F}\log|D_A\vee D_B|,\quad \Phi(W)=M(W)-mL(W).$$

Take an inclusion-maximal minimizer of $\Phi$ among subsets of $V$. Such a $W$ exists by finiteness. It minimizes over the trace partitions, which need not minimize over the larger class of covers above. In any counterexample $\Phi(W)<0$ and $\varnothing\ne W\subsetneq V$. Indeed at the two ends the energy vanishes, and at a singleton it equals $K(G,H)$ for the two fibres. Each used point of a counterexample gives negative energy there.

For **every** $W\subsetneq S\subseteq V$,

$$0< L(W)-L(S)\le M(W)-M(S)< m\left(L(W)-L(S)\right).$$

The upper bound follows from strict increase of $\Phi$. Every summand of $M$ decreases weakly. Its diagonal gives exactly the difference of the two $L$ values since $D_A\vee D_A=D_A$. See [Frankl.Refinement.Deepest.compare](lean/Frankl/TraceEnergy.lean) and [Frankl.Refinement.critical](lean/Frankl/PointEnergy.lean).

### Information in a union

For $A\in D$, write $D[A,S]$ for its fibre inside $D$ at $S$ and put $h_D(A,S)=\log|D|-\log|D[A,S]|$. Its mean is the entropy $H_D(S)$ of the trace of a uniform row on $S$. For nonempty $D,E$ and independent $A\in D,B\in E$ uniform within their families write

$$b(D,E;S)=\mathbb E\left[\log|D\vee E|-\log|D[A,S]\vee E[B,S]|\right].$$

[Frankl.Refinement.decoded and decoded_pair](lean/Frankl/DecodedLoss.lean) bound $b$ below by the entropy of **any** label of $(A,B)$ that can be read from every element of $D[A,S]\vee E[B,S]$. Group pairs by their label and use the log-sum inequality with the sizes of the label classes in the input and output. In particular one can read the pair of traces on $S\setminus\bigcup E$ and $S\setminus\bigcup D$ respectively. Since the inputs are independent, their entropies add.

For coincident coarse fibres that pair of traces is constant. Here closure puts the whole product of the two finer fibres inside the finer fibre containing $A\cup B$. Thus for the minimizing $W$ and every strict refinement as above, [Frankl.Refinement.Deepest.mask](lean/Frankl/VisibleLoss.lean) gives

```math
2\sum_{A,B\in F} h_{D_A}(A,S\setminus\bigcup D_B)
+\sum_{\substack{A,B\in F\\ A\cap W=B\cap W}} h_{D_A}(A\cup B,S)
< m\big(L(W)-L(S)\big).
```

The second sum is at least $L(W)-L(S)$ by its diagonal.

### Deletion within a fibre

Say $D$ **clears** $Q$ if $L\setminus Q\in D$ for every $L\in D$. This is a simultaneous deletion. Suppose $P,Q\subseteq S$ are disjoint, $D$ clears $Q$ and $E$ clears $P$. Then [Frankl.Refinement.route_bound](lean/Frankl/Restoration.lean) gives

$$H_D(P)+H_E(Q)\le b(D,E;S).$$

For fixed $A,B$ use the outputs $(L\setminus Q)\cup(M\setminus P)$ for $L\in D[A,S],M\in E[B,S]$. They lie in $D\vee E$ and reveal $A\cap P,B\cap Q$. Adjoining the fixed set $(A\cap Q)\cup(B\cap P)$ recovers the original output $L\cup M$. The number of modified outputs is therefore at least the number of original outputs. Apply the decoding inequality.

Fix any nonempty $T\subseteq V\setminus W$. Put $r(D)=2$ if all rows of $D$ avoid $T$, $1$ if $D$ clears $T$ and some row meets $T$, and $0$ otherwise. Taking one of $P,Q$ empty gives

$$r(E)H_D(T)+r(D)H_E(T)\le 2 b(D,E;T).$$

For example when $E$ avoids $T$ the second entropy is zero and $E$ clears $T$. See [Frankl.Refinement.charges](lean/Frankl/EraseCost.lean). Sum with the fibre probabilities and apply strict increase at $W\cup T$. Since $L(W)>L(W\cup T)$, it follows that $\sum_A r(D_A)< m$. Equivalently [Frankl.Refinement.Deepest.imbalance](lean/Frankl/EraseBalance.lean) gives

```math
|\{A\in F:\text{every row of }D_A\text{ avoids }T\}|<
|\{A\in F:D_A\text{ fails to clear }T\}|.
```

If at least half the rows of $F$ avoid $T$, some fibre both meets and avoids $T$ on different rows and either fails to clear $T$ or has strictly more avoiding rows than meeting rows. Otherwise $r(D)|D|$ would dominate twice the number of avoiding rows on every fibre.

In particular for **each** $x\in V\setminus W$ with $2d_F(x)\le m$, there are rows $A,B$ of the same fibre with $x\notin A$, $x\in B$, and at least one of $`A\cup\{x\}`$ and $`B\setminus\{x\}`$ absent from $F$. When more rows avoid $x$ than contain it, insertion cannot pair all avoiding rows. See [Frankl.Refinement.Deepest.local_gap and unpaired](lean/Frankl/LocalDefect.lean). All points outside $W$ satisfy the degree condition in a counterexample. These results leave open the possibility of dependencies between all the remaining points.

## Products of Boolean traces

[Frankl.BooleanTrace](lean/Frankl/BooleanTrace.lean) means that $D$ is union-closed and projection onto $P$ is a bijection from $D$ onto $2^P$. Points outside $P$ can depend on several marks. The empty tracing set works precisely for singleton families. Each mark occurs in half the members. Every point used by $D$ occurs in at least half the members. Indeed, if some row omits it, choose a maximal such row. That row omits some mark, and any row containing this mark must contain the point by maximality and closure.

For two such families $D,E$ marked by $P,Q$, let $X,Y$ be uniform in $D,E$. [Frankl.boolean_product](lean/Frankl/BooleanProduct.lean) gives

$$\log_2 |D\vee E|\ \ge\ \mathbb E |P\setminus Y|+\mathbb E |Q\setminus X|.$$

Suppose first that every mark in $P$ occurs in $E$. Let $B$ be the member of $E$ with empty trace on $Q$. Union with $B$ leaves each member of $E$ unchanged by injectivity of projection, so $B$ is least. The first expectation is at most $|P\setminus B|/2$. Unions with $B$ realize every trace on $P\setminus B$. Thus the first expectation costs at most half the available logarithm. The symmetric argument covers the other term when all its marks occur in $D$. Otherwise split the family with a missing mark at that mark. Both halves admit all the remaining marks. The two products with the other family are disjoint, so the logarithm of their total size in bits is at least one plus the mean of their logarithms. The missing mark contributes exactly one, and the other terms average. This proves the claim by induction.

[Frankl.weighted_product](lean/Frankl/TracePrices.lean) sums this bound for any finite list with nonnegative real weights $w_i$. Every positive-weight entry $D_i$ must admit its own Boolean trace. When $2\sum_i w_i p_i(x)\le\sum_i w_i$ at every point, where $p_i$ is relative frequency, we get

$$\sum_{i,j}w_iw_j\log |D_i\vee D_j|\ \ge\ \Big(\sum_i w_i\Big)\sum_i w_i\log |D_i|.$$

The formal version uses weighted absences, with zero weights contributing zero even for empty entries. If every point of $F$ occurs at most half the time, a negative quadratic form on a row cover forces a positive-weight block with no Boolean trace. Negative energy of a trace partition likewise forces such a fibre. See [Frankl.Mixture.required_block and Frankl.Refinement.required_fibre](lean/Frankl/BooleanCover.lean). Neither implication requires $F$ itself to be closed. For a closed $F$ all its fibres are closed.

## Equivalence with a two-family inequality

[Frankl.conjecture_iff_pair](lean/Frankl/PairTransfer.lean) equates the locked conjecture with [Frankl.PairCriterion](lean/Frankl/PairCriterion.lean). Let $A_i$ be a list of $t$ nonempty finite union-closed families of finite sets on any common ground. Entries may repeat. Set $p_i(x)=d_{A_i}(x)/|A_i|$. Then the assertion to prove is

$$\left(\forall x,\quad 2\sum_i p_i(x)\le t\right)
\quad\Longrightarrow\quad
\sum_{i,j}\log |A_i\vee A_j|\ \ge\ t\sum_i\log |A_i|.$$

All ordered pairs, including the diagonal, occur. The empty list gives equality. Equivalently, on drawing two independent uniform entries from a nonempty list, taking their union product cannot lower the expected logarithm of the family size under the frequency hypothesis. The preceding Boolean trace theorem proves this for one class of lists.

**From a counterexample to a strict loss.** Split a finite counterexample $F$ at any used point. Repeat the two fibres $G,H$ according to their respective sizes $g,h$, with $H$ the fibre containing the point. The mean frequencies are those of $F$. The difference of the two sides equals $gh\log(|G\vee H|^2/(gh))$. Since $G\vee H\subseteq H$ and $0< h< g$, the difference is negative. See [Frankl.Counterexample.pair and Frankl.PairCriterion.conjecture](lean/Frankl/TraceWitness.lean).

**From a strict loss to a counterexample.** [Long, Lemmas 2 and 3](https://hexagonmath.org/pdf/2612.06645v2#page=2) use products over permutations, repeated powers and a neutral entry. Lemma 2 requires a strict average loss at every arity from two through the length of the list, sampling distinct positions. Here a separate construction obtains all required control from pairs alone.

Write $L=\sum_i\log |A_i|$ and $M=\sum_{i,j}\log |A_i\vee A_j|$, so $tL-M>0$. Let $T$ contain all original points used. On disjoint new points $V$ take the three families $`\{\varnothing\}`$, $2^V$, $`\{V\}`$. In [Frankl.Phase.state_pair](lean/Frankl/StateSums.lean) their mean log size is unchanged by taking two independent entries. Three of the nine ordered pairs leave the new coordinates free. Only eight of the twenty-seven ordered triples avoid forcing all of $V$.

Repeat each original entry $r$ times and take its product with each of the three states. Append one $`\{\varnothing\}`$. Put $n=rt$, $s=3n+1$, $a=|T|\log 2$, $b=|V|\log 2$. The new mean frequencies are [strictly below half](lean/Frankl/PaddedFrequencies.lean). The new [logarithmic sums](lean/Frankl/PaddedProducts.lean) satisfy

$$L'=3rL+nb,\qquad M'=9r^2M+3n^2b+2L',\qquad sL'-M'=9r^2(tL-M)-r(3L+tb).$$

For each ordered triple take [an upper bound on the possible unions](lean/Frankl/TripleCover.lean) consisting of all subsets of $T\sqcup V$, requiring all of $V$ whenever any of the three states forces it. This family absorbs unions with any subset of the ambient ground. Its log size [summed over all triples](lean/Frankl/TripleSum.lean) is

$$s^3 a+(2n+1)^3 b.$$

Choose $|V|=128|T|+1$ and then $r\ge64$ sufficiently large. The pair difference is positive. The triple sum is [less than $(s-1)(s-2)L'$](lean/Frankl/TripleGap.lean), since $(3n)(3n-1)n-(2n+1)^3>n^3/2$ and $s^3\le64n^3$. These constants only witness that finite choices exist.

[Frankl.Phase.Buffered.separate](lean/Frankl/SymmetricProducts.lean) takes the product over permutations of this list, on disjoint copies of the ground. All resulting entries have the same size $m$. Every distinct pair gives a product of size below $m$. Each triple of distinct indices has a corresponding absorbing family of size below $m$. Indeed the all-triples estimate bounds the sum over distinct triples by nonnegativity. The frequency bound survives averaging.

Raise each entry and each absorbing family to the same Cartesian power $q$. [Take the union](lean/Frankl/Assembly.lean) of the entries, the distinct pair products and the absorbing families for distinct triples. This family is union-closed. Overlaps between entries are contained in pair products. Hence the [errors in counting size and degrees](lean/Frankl/AssemblySize.lean) are bounded by constants depending on $s$ times $(m-1)^q$. At each point the deficit of twice its degree in the sum of the entries is at least $m^{q-1}$, by integrality before taking powers. [Frankl.Phase.Separated.counterexample](lean/Frankl/AssemblyPower.lean) chooses a finite $q$ making all these deficits strict in the assembled family. This proves [Frankl.PairWitness.refutes](lean/Frankl/PairTransfer.lean).

## Two families with complementary degrees

These [three criteria](lean/Frankl/CrossCriterion.lean) each quantify over two nonempty finite union-closed families $F,G$ of finite sets on a common ground. Neither must contain the empty set. For the first two assume $p_F(x)+p_G(x)\le 1$ for every point, where $p_F=d_F/|F|$ and $p_G=d_G/|G|$.

* [Frankl.conjecture_iff_cross](lean/Frankl/AbsorbingPair.lean) gives equivalence to $|F\vee G|^2\ge |F||G|$.
* [Frankl.conjecture_iff_absorption](lean/Frankl/AbsorbingPair.lean) gives equivalence to $|F|\le |G|$ whenever also $F\vee G\subseteq G$.
* [Frankl.conjecture_iff_equal](lean/Frankl/EqualDegrees.lean) gives equivalence to the following purely integral statement. If $|F|=|G|=m$ and $d_F(x)+d_G(x)=m$ at every point of $\bigcup F\cup\bigcup G$, then there are at least $m$ distinct unions in $F\vee G$.

[Frankl.PairCriterion.cross](lean/Frankl/CrossBound.lean) applies the preceding inequality to just two entries. Conversely, split any finite counterexample at a point of **maximum** degree into the omitting family $F$ and the containing family $G$. Then $|G|<|F|$, $F\vee G\subseteq G$ and even $d_F(y)+d_G(y)\le |G|$ for each $y$. This proves the reduction to absorbing pairs.

### Imposing both equalities

Suppose the first criterion fails. Take the two products $F\times G$ and $G\times F$ on the same pair of disjoint grounds. [Frankl.Twin.swap](lean/Frankl/SwappedPair.lean) gives two families of the same size $m$ with degree sums at most $m$ whose union product has size $c< m$. Temporarily rename these products $F,G$.

Put $k=m!$. For each point choose $0\le a_x\le k$ satisfying

$$a_x(m-d_F(x))=k(m-d_F(x)-d_G(x)).$$

If the first bracket vanishes take zero. Otherwise it divides $k$. Choose $b_x$ by interchanging $F,G$. The same choices work for every positive Cartesian power in each copy. Use the same label $`i\in\{0,\ldots,k-1\}`$ across **all** copies in a row of a power. Replace each original coordinate in the row by two identical bits. In the first family force the first of the two bits to one whenever $i< a_x$, leaving its twin untouched. In the second do this on the opposite bit using $b_x$.

For $0\le j< k$, add a label coordinate $j$ in the first family when $i\le j$ and in the second when $i+j+1< k$. The [two chains of labels](lean/Frankl/TwinLabels.lean) are decreasing in $i$. They recover the index and have respective column counts $j+1$ and $k-j-1$. The untouched bits recover the row. Unions take the smaller label and the union of the original rows. Thus [both families are closed](lean/Frankl/TwinFamilies.lean), each with $km^q$ rows for power $q$. By the [degree formulas](lean/Frankl/TwinCounts.lean) the two counts add to $km^q$ at each used point.

Each cross union is determined by the two labels and the original union. Hence the number of cross unions is at most $k^2c^q$. [Frankl.Twin.Failure.power_size](lean/Frankl/TwinBalance.lean) takes $q$ large enough to give a strict deficit even after this factor. Thus any failure of the first criterion would violate the third as well.

## One shared bit

For an equal pair write $C=F\vee G$ and $m=|F|=|G|$. [Frankl.conjecture_iff_bit](lean/Frankl/SharedBit.lean) equates the locked statement with the existence, **for every equal pair**, of an injection

$$F\hookrightarrow C\times\{0,1\}.$$

There is no restriction on the relation between the input and the union. One bit is available for the entire row, including when a row is a word of length $n$ on disjoint grounds. [Frankl.EqualPair.power](lean/Frankl/SharedBit.lean) preserves the hypotheses. A strict loss $|C|<m$ would give $2|C|^n<m^n$ for some positive $n$. The cross unions of the powers belong to $C^n$, so that power could have no such injection.

### Changing the whole word

For finite families of finite sets, [Frankl.Whole.code_iff_cuts](lean/Frankl/WholeHall.lean) gives an exact test for a more restrictive code. The following three conditions are equivalent, even without the equal-pair hypotheses.

1. Choose an involution $s$ of $F$, allowing fixed points. Encode each $A$ injectively by a pair $(X,b)$. If $b=0$ use $X=A\cup B$ for some $B\in G$. If $b=1$ use $X=s(A)\cup B$ for some $B\in G$.
2. On some $D\subseteq F$ with $2|D|\ge|F|$, choose distinct unions $A\cup B_A$ with $B_A\in G$.
3. For every $S\subseteq F$,
   $$2|S|\le |F|+2|S\vee G|.$$

To get the matching, keep a larger bit class, applying $s$ to its inputs if the bit is one. Conversely [pair each unmatched input with a different matched input](lean/Frankl/WholeExchange.lean). Swap these pairs and fix the remaining rows. The bit distinguishes each unmatched input from its partner. The third condition follows by counting the matched members of $S$. To go back, add $\lfloor |F|/2\rfloor$ common dummy outputs to all neighborhoods and apply mathlib’s Hall marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`). Discard the dummy matches. On a power the involution may depend on the length and mix all positions.

### Containing unions and minimal obstructions

Suppose $F$ is union-closed. Replacing the partner family $G$ by $C$ allows **every** $X\in C$ containing the selected row. Indeed adjoining a member of $F$ preserves $C$, and if $A\subseteq X$ we may take $X$ itself as partner. On a layer $U$ of $F$ the neighborhood is still $U\vee C=U\vee G$, since $U\vee F=U$.

[Frankl.Whole.failure_iff](lean/Frankl/WholeLayer.lean) says that this containment code fails exactly when there is a layer $U$ of $F$ such that

$$2|U|>|F|+2|U\vee G|,\qquad
 2|S|\le |F|+2|S\vee C|\quad(S\subsetneq U).$$

Take a smallest violating set for the containment neighborhoods. [Raising](lean/Frankl/Raising.lean) preserves its size and places it inside its upward closure, so the containing neighborhood can only shrink. Thus we get a layer, and minimality holds against **all** its proper subsets.

Write $N=U\vee G$. [Frankl.Whole.Defect.size and lower](lean/Frankl/WholeDefect.lean) give

$$|U|=|N|+\lfloor |F|/2\rfloor+1,\qquad |U\cap D|>|N\cap D|$$

for every downward-closed region $D$ meeting $U$. The first equality follows by removing one input. For the second, removing $U\cap D$ removes at least $N\cap D$ from the neighborhood. Apply minimality to what remains.

For every minimal $A\in U$ and every $R\in G$, use the region of all subsets of $A\cup R$. It contains an output, so it contains at least two inputs. Joining $A$ to a different one produces a strict extension in $U$ inside $A\cup R$. For equal pairs, [Frankl.Whole.Defect.traces](lean/Frankl/WholeTraces.lean) now gives a set $W\subseteq(\bigcup U)\setminus A$ of size at least two meeting every member of $G$. For each nonempty $T\subseteq W$ some $L\in U$ and $X\in N$ satisfy

$$A\subseteq L\subseteq X,\qquad W\cap L=W\cap X=T.$$

This reuses [private points](lean/Frankl/PrivatePoints.lean). A singleton transversal in $\bigcup U$ would occur in every member of $G$ and at least once in $F$, violating the degree equation.

[Frankl.Whole.simultaneous](lean/Frankl/WholeTraces.lean) shows that $2|C|<m$ forces these layers in **both** directions. [Frankl.Whole.sufficient](lean/Frankl/WholeTraces.lean) would give Frankl's conjecture if no equal pair admitted both layers. This is a sufficient condition. The implication from two such layers back to $2|C|<m$ has not been established.

### Where the two layers meet

Let $U\subseteq F$ and $V\subseteq G$ be the two layers. [Frankl.Whole.overlap](lean/Frankl/CommonUnions.lean) gives

$$(U\vee G)\cap(F\vee V)=U\vee V.$$

For an output with both representations, join its two left constituents and its two right constituents. The layer property puts the resulting rows in $U$ and $V$.

Choose an inclusion-minimal $X\in U\vee V$. Use subscripts $X$ for the rows contained in $X$. Write $P$ for the points present in some but absent in other rows of $U_X$, and $Q$ for the corresponding points of $V_X$. Every $A\in U_X$ and $B\in V_X$ satisfy $A\cup B=X$. Hence every member of $V_X$ contains $P$ and every member of $U_X$ contains $Q$. In particular $P$ and $Q$ are disjoint.

[Frankl.Whole.common and Defect.touches](lean/Frankl/CommonUnions.lean) give more. Both sets are nonempty. Every member of $G_X$ meets $P$, and every member of $F_X$ meets $Q$. Indeed, if $B\in G_X$ avoided $P$, adjoining $B$ would preserve every distinction among the rows of $U_X$. This would inject $U_X$ into $(U\vee G)_X$, contradicting the lower-region inequality. Exchange the families for the other direction.

For each $x\in P$, [Frankl.Whole.MinimalUnion.outside](lean/Frankl/CommonUnions.lean) counts exactly $d_F(x)>0$ rows of $G$ omitting $x$. All are outside $V_X$. This conclusion allows such a row to be in $G_X\setminus V_X$, where it must meet $P$ at a different point. It also allows the row to extend outside $X$. The pointwise counts do not specify which omissions occur together.

## Limits of local encoding rules

### Retaining the input and exchanging bits

Use the points $a,b,t,u,v$ in that order. Write a string of letters for the corresponding set and put $T=tuv$. In [Frankl.TagExample](lean/Frankl/TagExample.lean) the first family consists of all subsets of $uv$ and the four sets obtained by adjoining a subset of $ab$ to $T$. The second family consists of $a,b,at,bt,ab,abt,abuv,abtuv$. Their degree vectors are $(2,2,4,6,6)$ and $(6,6,4,2,2)$.

The four inputs containing $T$ have only three possible containing unions. In the third power $64>2\cdot27$. [Frankl.TagExample.three_blocks and finite_labels](lean/Frankl/TagExample.lean) exclude retaining the original input with one bit on that power and with any fixed finite supply of labels on some power.

[Frankl.TagExample.shared](lean/Frankl/TagExchange.lean) does encode every length with one bit by switching all letters together. Exchange each low letter, a subset of $uv$, with the high letter obtained by relabeling $u,v$ as $a,b$ and adjoining $T$. Choose the orientation with at least as many low as high letters. At a high letter adjoin $b$ if present and $a$ otherwise. To decode it suffices to know whether $a$ was present originally in that orientation. Each low letter can store such a bit by adjoining $a$ or $b$. The outputs reveal the high positions via $t$, so the decoder knows the same assignment of high positions to low positions. [Frankl.Exchange.Rule.code and sufficient](lean/Frankl/BitExchange.lean) give the general construction and its consequence for cardinalities.

### Two positions

[Frankl.Exchange.two_positions](lean/Frankl/TwoPositions.lean) shows that a common letterwise involution at length two requires

$$|U|^2\le 2|U\vee G|\,|C|\qquad(U\subseteq F).$$

Use inputs in $U\times s(U)$. Either the first union is in $U\vee G$ or the second is, according to the bit.

Here is the [equal pair](lean/Frankl/WindowBalance.lean) used to violate this condition. Take disjoint sets $T,Z$ of sizes $104,98$. The first family consists of the proper subsets of $T$ together with $U$, all $2^{98}$ sets containing $T$ on this ground. To construct the second, first work on $P\sqcup Z$ where $P$ consists of a copy of $Z$ and four special points. Use every proper subset of $P$ and, for each $j\in Z$, all rows consisting of $j$ together with a subset of $P$ in the following interval.

* In the copy of $Z$, require $j,j+1,j+2$ present and $j+3$ absent, modulo 98.
* Require special point $\min(3,\lfloor j/2\rfloor)$ present for $j<53$ and absent otherwise. Indices start at zero.

Each interval has 97 free points. Distinct labeled branches intersect in the unlabeled part, and each branch is closed under intersections. [Frankl.Window.masks and weights](lean/Frankl/WindowMasks.lean) check the incidence counts. Each point of $P$ is forced present twice more often than absent. Duplicate the first special point twice to reach $T$, then complement each row. The [counts](lean/Frankl/WindowDegrees.lean) before complementation give size $2^{104}+2^{98}-1$, degree $2^{103}+2^{98}-1$ on $T$ and $2^{97}$ on $Z$, as in the first family.

Every member of the resulting $G$ misses at most one point of $Z$. Thus $|U\vee G|\le99$ and $|C|\le99\cdot2^{104}$. [Frankl.Window.no_flip](lean/Frankl/WindowObstruction.lean) excludes every such involution. Since $\varnothing\in F$, one has $G\subseteq C$ and the unrestricted inequality holds.

Take the two products $F\times G$ and $G\times F$ on disjoint grounds. [Frankl.Window.symmetric, neither_empty and symmetric_size](lean/Frankl/SymmetricEscape.lean) verify the equal-pair hypotheses, the absence of empty rows and the unrestricted inequality. In the forward direction designate $U\times G$ and in the reverse direction $G\times U$. [Frankl.Window.both_escape](lean/Frankl/SymmetricEscape.lean) applies to any one-bit injection on two letters, in either direction. For any two subsets of the input alphabet each the size of the designated family, some input in their product has **neither** output letter containing any designated row. Indeed at most $4\cdot99|C|^3$ outputs with a bit can have such a containment, fewer than the inputs in the rectangle. This also excludes separate fixed permutations of the alphabet for each position and bit. Take the preimage of the designated family in the first position for bit zero and in the second for bit one.

### Allowing the complement

[Frankl.SignedCover](lean/Frankl/SignedCover.lean) asks for distinct pairs of a cross union and a label. For each input separately the union must contain the input or its complement on the joint ground. The choice need not be encoded by the label.

Use an auxiliary [equal pair](lean/Frankl/TripleBalance.lean) with eight label coordinates, twelve ordinary points, and a marker for each triple of ordinary points. For each index $0\le i<8$ and each subset $Y$ of the ordinary points, use the two [label chains](lean/Frankl/TwinLabels.lean) described above with $k=8$. In the first family include all markers if $i=0$ and none otherwise. In the second include precisely the markers for triples meeting $Y$. Both families are union-closed. A marker occurs in fractions $1/8$ and $7/8$ respectively. Choose the $28672$ inputs of the first family with $i>0$.

For a cross union formed using index zero in the first family, the label and marker parts are full. There are at most $4096$ such outputs. Otherwise retain all $7\cdot8$ pairs of indices in the count. The ordinary part $Y$ and the ordinary part $M\subseteq Y$ contributed by the second row determine the markers. There are $3^{12}$ such pairs. If the output contains the complement of a chosen input, every marker must occur. Then $M$ meets all triples, so $Y$ misses at most two points. This leaves $1+12+66=79$ possibilities for $Y$ and fixes the markers. The [counts](lean/Frankl/TripleCounts.lean) and [coverage argument](lean/Frankl/MarkerCover.lean) give

$$b=4096+56\cdot3^{12},\qquad r=4096+56\cdot79$$

as upper bounds on all outputs and on outputs covering a complement, respectively.

Take the previous pair on $T\sqcup Z$ times eight copies of this auxiliary pair. Use $U$ times eight copies of the chosen inputs. Covering the input restricts the first factor, while covering its complement restricts every auxiliary factor. The [product argument](lean/Frankl/SignedProduct.lean) leaves too few labeled outputs since

$$2\big(99b^8+99\cdot2^{104}r^8\big)<2^{98}\cdot28672^8.$$

[Frankl.SignedExample.one_bit and finite_labels](lean/Frankl/SignedExample.lean) exclude two labels here and any prescribed finite number on some positive power. The complement choice is for the entire row. [Frankl.SignedExample.unrestricted](lean/Frankl/SignedExample.lean) still gives the required number of cross unions. The first factor has an empty row on the left and each auxiliary factor has one on the right.

## Remaining implication

The missing implication for the unrestricted bit is $m\le 2|F\vee G|$ for every equal pair. The layer argument would suffice if one could exclude simultaneous defects. The lower-region inequalities apply separately to two different layers. I have no argument combining them with the degree equations on the full families.

For equal sizes and complementary degrees the remaining question is whether at least $m$ distinct cross unions must occur. The two-family inequality is open for general entries. The Boolean trace argument uses both the least member and a full set of independent marks. A three-row chain has a least member but cannot have a bijective trace on a power set. I have not proved the bound on distinct cube traces. The other equivalences leave open the case of a large balanced subfamily. Its complement may contain fewer than half occurrences of a point, and union closure applies to the whole family. The projection entropy inequality with $W=\bigcup F$ reduces to Reimer's average-size bound. For sparse families this can be below half the size of the ground, and I have not deduced the half bound by choosing other $W$. The projection counts apply across every cut of a minimal trace. I have not ruled out a family satisfying all of them. In particular, mutual incomparability of two columns on one set of pair bases causes no contradiction by itself. In the formulation with layers, the locally forced point $z$ can differ from the point $y$ used to count gains. The endpoint estimate uses a different distribution from the uniform distribution on the family. For instance, for $`G=\{\varnothing,\{1,2\},\{1,3\},\{1,2,3\}\}`$ the empty set lies in no interval of maximum width. [Tests of stronger claims](docs/obstructions.md) record limits on the proposed reductions.

## Reproduction

From the repository root with its pinned Lean toolchain and dependencies, run

```sh
lake build Frankl
sh scripts/run.sh Frankl conjectures/partial/frankl-union-closed/lean/Frankl none
sh scripts/run.sh Frankl.CommonUnions conjectures/partial/frankl-union-closed/lean/Frankl/Whole none
```

The [main audit](lean/Frankl/Audit.lean) includes the equivalences and the examples. The [whole-word audit](lean/Frankl/Whole/Audit.lean) covers the matching and layer arguments. Each script invocation checks the axioms and replays the export with `lake check --from-export` in paranoid mode.
