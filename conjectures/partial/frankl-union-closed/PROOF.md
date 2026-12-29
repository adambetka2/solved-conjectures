# Frankl's union-closed sets conjecture

**Partial result.** The [locked statement](lean/Frankl/Statement.lean) asks whether every finite family of distinct sets closed under pairwise unions, with at least one nonempty member, has a point in at least half the members. See the [statement and source](docs/statement.md) and [literature review](docs/literature.md).

[Frankl.conjecture_iff](lean/Frankl/Reduction.lean) reduces this to ruling out a smallest finite counterexample. One can retain a witness to nonemptiness and a distinguishing coordinate for each pair of members, including when some members are infinite. For the resulting finite family $F$ we minimize the number of members, then the number of points used. All auxiliary families use the same ambient type as $F$. The parameters $r,n,t,c$ are natural numbers. The conditions below are necessary for every such $F$.

## Deleting several members

Write $d_G(x)$ for the number of members of $G$ containing $x$. Let $T_c(G)=\{x:d_G(x)>c\}$. Define $J_G(T)$ to consist of the members $A$ for which some $x\in A$ has the following property.

$$x\in B,\quad B\in G,\quad B\subseteq A\qquad\Longrightarrow\qquad T\subseteq B.$$

For nonempty $T$, the complement $G\setminus J_G(T)$ is exactly the union closure of the members that miss some point of $T$, provided that $G$ is union-closed. See [Frankl.joint_closed and Frankl.joint_minimal](lean/Frankl/Obstruction.lean).

[Frankl.Smallest.obstruction](lean/Frankl/Obstruction.lean) applies to any union-closed $G$ on the same type with $|G|=2r+1+n$, $0<r$, $2r+1<|F|$ and $d_G(x)\le r+n$ for every $x$. There exists an integer $0\le t<n$ with

$$|J_G(T_{r+t}(G))|\le t.$$

Indeed, if each of these sets has more than $t$ members, after $t$ deletions it still contains a member $A$. Take its witness $x$ and remove a minimal remaining subset of $A$ containing $x$. A union expressing that member would need a constituent containing $x$. Hence the remaining family is union-closed. This deletion hits every point of $T_{r+t}(G)$. After $n$ deletions, all degrees are at most $r$ in a family of $2r+1$ members, contrary to minimality. [Frankl.joint_trim](lean/Frankl/Obstruction.lean) gives this construction without an assumption about Frankl's conjecture.

## Constraints in every projection

Fix any used $i$. Erase $i$ and remove duplicate rows to get $G$. Write $P$ for the rows with both lifts in $F$, and $H$ for rows with only the lift omitting $i$. For $z\ne i$ the [counting identities](lean/Frankl/Projection.lean) are

$$|G|+|P|=|F|,\qquad d_G(z)+d_P(z)=d_F(z).$$

Write $m=|G|$ and $g=\max_z d_G(z)$. [Frankl.Smallest.cut](lean/Frankl/Cuts.lean) gives nonnegative integers $c<g$ and $t=c+g+1-m$ with the following simultaneous properties for $T=T_c(G)$.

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

$\sum_{i,j} w_{ij}=\sum_{x\in S}(r_x^2-s_x^2),\qquad \sum_i w_i=\sum_{x\in S}(r_x-s_x).$

[Frankl.square_width and Frankl.expansion](lean/Frankl/Growth.lean) count omissions on ordered pairs. If some width is positive and each varying point occurs in fewer than $N$ of the $2N$ endpoints, the first sum strictly exceeds $N$ times the second.

Suppose that each interval $[a_i,b_i]$ lies in a finite union-closed family $G$ of finite sets and has the largest possible width $d>0$ among all such intervals in $G$. Then some varying point belongs to at least $N$ endpoints. Indeed, the union of an arbitrary member of each of two intervals ranges over the entire interval $[a_i\cup a_j,b_i\cup b_j]$. Hence $w_{ij}\le d$ for all pairs. See [Frankl.interval_union and Frankl.maximal_intervals](lean/Frankl/Intervals.lean). Repetitions are allowed.

[Frankl.equal_width, Frankl.equal_omissions and Frankl.common_directions](lean/Frankl/Intervals.lean) give the equality conditions. Assume $w_i=d$ and $w_{ij}\le d$ for all indices, and assume every varying point occurs in at most $N$ endpoints. Each varying point then occurs in exactly $N$ endpoints and $w_{ij}=d$ for every pair. Under these same assumptions, if one upper endpoint contains all the others, the sets $b_i\setminus a_i$ coincide.

## Moving duplicate rows after projection

A **layer** of a union-closed family $F$ is an upward-closed subfamily relative to $F$. Give a finite indexed collection of layers $U_i$ equal weight per row occurrence. Write $N=\sum_i |U_i|$ and $D(y)=\sum_i d_{U_i}(y)$. If a counterexample exists on a fixed type, there is a union-closed family $F$ with nonempty ground and a collection of layers satisfying $2D(y)<N$ for every $y$, with the ground of $F$ as small as possible among all such choices on this type. The minimum ranges over finite index sets in any type in the same universe as the ambient type. See [Frankl.Counterexample.narrow](lean/Frankl/Layers.lean). This minimization is separate from the minimization of ordinary families above. It uses only the direction from a counterexample to a weighted one.

Fix a used point $x$, let $G$ be the projection of $F$ erasing $x$, and let $P_i$ be the pair bases within layer $U_i$. For each $i$ there is a layer $J_i$ of $G$ with $|J_i|=|P_i|$ such that $|J_i\setminus S|\le |P_i\setminus S|$ for every layer $S$ of $G$. See [Frankl.raise_layer](lean/Frankl/Raising.lean). By [Frankl.Raised.matching](lean/Frankl/Relocation.lean), for **any** such $J_i$ there is a bijection

$f_i:P_i\setminus J_i\longrightarrow J_i\setminus P_i,\qquad A\subseteq f_i(A).$

For every choice of such layers and bijections [Frankl.Narrow.transfer](lean/Frankl/Forcing.lean) gives some $y$ in the ground of $G$ for which

$N\le 2\left(D(y)+\sum_i|\{A\in P_i\setminus J_i:y\in f_i(A)\setminus A\}|\right).$

At least one move contributes to this sum. For every moved $A$, put $B=f_i(A)$. Then $B\notin F$ and $B\cup\{x\}\in U_i$. There is a largest $C\in F$ contained in $B$. It belongs to $P_i$ and satisfies $A\subseteq C\subsetneq B$. For some $z\in B\setminus A$, every member of $F$ contained in $B\cup\{x\}$ and containing $z$ also contains $x$. See [Frankl.Layer.destination and Frankl.Relocation.forcing](lean/Frankl/Forcing.lean).

A form independent of the chosen bijections is [Frankl.Narrow.boundary](lean/Frankl/Boundary.lean). For every used $x$ there exists a single $y$ in the projected ground such that for **every** collection of layers $S_i$ of $G$,

$N\le 2\left(D(y)+\sum_i\left(|\{A\in P_i\setminus S_i:y\notin A\}|+d_{S_i\setminus P_i}(y)\right)\right).$

The first term in each summand counts possible starting rows outside the cut, the second counts possible destinations inside. Any move gaining $y$ must use at least one of the two, since $S_i$ is upward-closed.

### Argument

One can raise each $P_i$ by moving a row to any empty position above it until the sum of row sizes is maximal. The number of rows outside any layer never increases. For Hall's condition on the unmatched rows, use as $S$ the upward closure of an arbitrary subset of those rows and cancel the rows common to $P_i$ and $J_i$ inside $S$. The projected copy of $U_i$ is already a layer of $G$ by union closure. Use that copy and $J_i$ as two new layers. Their sizes sum to $|U_i|$. The ground has decreased, so the new layers have a point of frequency at least half. The matching counts exactly how many occurrences of that point were gained. To obtain the local implication, take any point of $B\setminus C$. A row through it contained in $B$ would contradict maximality of $C$.

## Remaining implication

The projection constraints have been derived separately for every direction. They have not yet been shown inconsistent for a single family. In particular, mutual incomparability of two columns on one set of pair bases causes no contradiction by itself. In the formulation with layers, the locally forced point $z$ can differ from the point $y$ used to count gains. The endpoint estimate uses a different distribution from the uniform distribution on the family. For instance, for $G=\{\varnothing,\{1,2\},\{1,3\},\{1,2,3\}\}$ the empty set lies in no interval of maximum width. [Tests of stronger claims](docs/obstructions.md) record three limits on the proposed reductions.

## Reproduction

From the repository root with its pinned Lean toolchain and dependencies, run

```sh
lake build Frankl
sh scripts/run.sh Frankl conjectures/partial/frankl-union-closed/lean/Frankl none
```

The [audit roots](lean/Frankl/Audit.lean) include the equivalence and the necessary conditions. The second command checks the axioms and replays the export with `lake check --from-export` in paranoid mode.
