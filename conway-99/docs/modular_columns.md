# Reconstruction from 76 vertices

For the [unrestricted existence question](../lean/Conway99/MathlibStatement.lean#L95)
the [76-column criterion](column_weights.md#an-equivalent-construction-on-76-columns)
uses a prescribed block $B$ of size 76 and a $76$ by $23$ incidence
block $D$. This paper argument gives a criterion using **only the
induced graph $`B`$** as input. For a suitable choice of the 76
vertices in any solution, every omitted entry is recoverable by the
operations below, up to naming the omitted vertices. In this choice
$D$ contains eleven distinct coordinate rows as actual rows, not
just as integral combinations. No example of the required $B$ is
known here.

## The criterion

Start with a simple graph on 76 vertices, of adjacency matrix $B$.
For any current order $99-t$ define
```math
 C=12I+2J-B^2-B .
```
If the graph comes from deleting $t$ vertices of a solution, then
$C=DD^t$ for the current incidence matrix to the omitted vertices.
In particular $C_{ii}$ is the number of omitted neighbours of $i$.
The following instructions concern matrices over the integers and
rationals. A failed requirement rejects the input.

1. Require eleven positions $s$ with $C_{ss}=1$ and pairwise distinct
   columns $C_{*,s}$. Use their columns to append the corresponding
   eleven vertices, one at a time by the rule below. Recompute $C$
   after each enlargement.
2. Apply the same rule twice more, using any diagonal one each time.
   This reaches 89 vertices.
3. For $1\le t\le10$, continue using diagonal ones whenever available.
   If none is available, use the rule for diagonal twos below.
4. Let $B_0$ be the original matrix and $D_0$ the 23 appended
   columns restricted to the original 76 rows. Require just the
   following Gram identity on those 76 positions,
   ```math
   D_0 D_0^t=12I+2J-B_0^2-B_0 .
   ```

The existence of a successful input is equivalent to existence of
a Conway graph. In particular the original 76 positions suffice for
the check in step 4. We need no pair tests involving appended
vertices. The recovered incidence columns are the certificate.

**Appending one vertex.** Once the column $d$ of its incidences to
the current vertices is known, append it and its transpose with a
zero diagonal entry. At a diagonal one, take $d=C_{*,s}$. Indeed the
corresponding row of $D$ is a coordinate row. Two such rows agree
exactly when the corresponding columns of $C$ agree. Require $d$
to be binary in every use of this operation.

The first eleven columns can be recognized by grouping the columns
at diagonal ones by equality. Additional diagonal ones can be used
in any order. If an omitted vertex was the only omitted neighbour
of a current vertex, it stays so until it is appended. More generally
if some sequence of $k$ appends by diagonal ones is possible, any
choice of a first diagonal one allows at least $k-1$ further appends.
Use the same sequence, skipping the already appended vertex if it
occurs. This justifies free choice in the first two steps, provided
a suitable sequence exists.

## Recovering a column from diagonal twos

Here $1\le t\le10$. We prove the rule on any actual induced
subgraph, assuming there is no diagonal one. Regard each row of
$D$ of weight two as an unordered pair of omitted vertices. A pair
occurs at most twice, by the common-neighbour bound on its endpoints.
Equal pairs can be identified by an entry two of their Gram matrix.
Among different pairs, intersection is recorded by an entry one.

For three distinct pair rows $i,j,k$ meeting pairwise, form
```math
 d=(C_{*,i}+C_{*,j}-C_{*,k})/2 .
```
If this vector is integral it is the column for the common endpoint
of the first two pairs. Indeed the three pairs form either a triangle
or three edges at a common centre. In the triangle case the formula
is the desired column. In the second case the underlying linear
combination of incidence vectors has four odd numerators. A current
row meeting those four positions exactly once gives a nonintegral
entry of $d$.

For that last assertion, among four omitted positions there are
$56$ incidences in the full graph and at most $12$ incidences of
unordered pairs with a common neighbour. Thus at least $56-24=32$
vertices meet the four positions exactly once, of which at most ten
are omitted. This proves the distinction. Equivalently, on the graph
whose vertices are distinct pair rows with intersection recorded
by adjacency, the triples having even column sum modulo two are
precisely its triangles arising from three edges of a triangle of
omitted vertices.

If no such triangle exists, the argument below gives five different
pair rows meeting pairwise. These necessarily have a common centre.
Use the column whose entry at $x$ is one exactly when $C_{xi}>0$
for every one of these five rows $i$. Indeed any row meeting all
five pairs but missing the centre contains all five other endpoints.
We will show that every row has weight at most four in this case.

### Why these rules suffice

Write $a_i$ for the current row weights of $D$, $d_j$ for the
degrees in the omitted induced graph, and $N_2$ for the number
of rows of weight two, counting repetitions. The graph equations
give
```math
 \sum_i a_i=14t-\sum_j d_j,\qquad
 \sum_i a_i(a_i-2)=t(2t-16)-\sum_j d_j(d_j-1).
```
For the second identity sum $(A\mathbf1_U)^2$ over all coordinates,
where $U$ is the omitted set, and subtract the internal square
sum and twice the boundary size. Since there is no row of weight
one, subtraction gives
```math
 2N_2=t(29-2t)+\sum_j(d_j-1)^2+
          \sum_{a_i\ge3}a_i(a_i-3).
 \tag{1}
```

Let $H$ be the simple graph on the omitted vertices with the distinct
pairs as edges. If $H$ has no triangle, it has at most $t^2/4$ edges.
Indeed the degrees at the ends of each edge sum to at most $t$,
so the sum of squared degrees is at most $t|E(H)|$. Apply
Cauchy–Schwarz. By multiplicity at most two this gives
$2N_2\le t^2$. Formula (1) excludes $t\le9$. At $t=10$ it yields
$2N_2\ge90$, so $H$ has at least 23 edges and a vertex of degree
at least five.

If any $a_i\ge5$, (1) gives $2N_2\ge100$. Equality is forced,
with $d_j=1$ throughout, a row of weight five and every other
positive row of weight two or three. Also $H$ is a regular
triangle-free graph of degree five by equality in Cauchy–Schwarz.
It is $K_{5,5}$, since the five neighbours of a vertex form an
independent set and must see every other vertex. Every edge occurs
twice. Thus a row of weight at least three cannot meet both sides,
since any cross pair already has two common neighbours. The row of
weight five occupies one whole side. No other row of weight at least
three can touch that side, since it would share at least three
neighbours with the row of weight five. Each omitted vertex on that
side consequently has only eleven current neighbours, ten from
pairs and one from this row, whereas $14-d_j=13$. This contradiction
proves the weight bound.

The rules can recognize a star by taking two meeting pairs and every
other pair forming a nontriangle triple with them. Thus these tests
only read the given Gram matrix. They require no guessed factorization.

## Choosing the 76 vertices in a graph

We first obtain eleven vertices $S$ each with a private neighbour,
meaning a vertex outside $S$ adjacent to that member and to no other
member of $S$. We also require fourteen vertices outside $S$ having
no neighbour in $S$.

Choose $S$ uniformly among the eleven-element sets. Write $Z$ for
the number of vertices outside $S$ with no neighbour in $S$. Each
closed neighbourhood has size fifteen. Two such sets meet in three
positions on an edge and two on a nonedge. Hence
```math
 \begin{aligned}
 \mathbb E Z&=99\binom{84}{11}/\binom{99}{11}>14.5,\\
 \mathbb E Z^2&=\mathbb E Z+
 (99\cdot14\binom{72}{11}+99\cdot84\binom{71}{11})/\binom{99}{11},
 \qquad \mathop{\mathrm{Var}}Z<4.
 \end{aligned}
```
By Cauchy–Schwarz applied to $(Z-13)\mathbf1_{Z>13}$,
```math
 \Pr(Z\ge14)\ge
 \frac{(\mathbb E Z-13)^2}{\mathop{\mathrm{Var}}Z+(\mathbb E Z-13)^2}
 >\frac9{25}.
```

Now fix $s\in S$. The 14 neighbours of $s$ are matched. Each
of the other 98 possible choices for a member of $S$ prevents
exactly two of these 14 from being private neighbours. A member of
the neighbourhood prevents itself and its mate. An exterior vertex
prevents its two parents. Thus the 98 forbidden pairs form $K_{14}$
with a second copy of the seven matching edges, by the
[root neighbourhood description](outer_triangles.md#the-completion-conditions).
Failure at $s$ occurs precisely when the ten other selections cover
all fourteen endpoints. The number of such selections is
```math
 \sum_{a+b\le7}(-1)^b\binom7a\binom{7-a}b 2^b
   \binom{\binom{14-2a-b}2+7-a-b}{10}
 =183587070156 .
```
This is inclusion–exclusion on uncovered endpoints. A set of
endpoints to avoid contains both ends on $a$ matching edges and
one end on $b$ further edges. The denominator is
$\binom{98}{10}=14005614014756$. The expected number of failures
in $S$ is therefore less than $3/20$. The two requirements hold
simultaneously for some $S$.

Reserve one private neighbour for each member of this $S$.
From the untouched vertices choose a set $U$ of size fourteen.
There is some $x$ outside $U$ with one or two neighbours in $U$.
Indeed, writing $z_x=|N(x)\cap U|$, the
[boundary estimate](column_weights.md#finding-a-suitable-set-in-every-graph)
at $L=3$ gives
```math
 \sum_{x\notin U}z_x(z_x-3)\le |U|(2|U|-29)<0.
```
Reserve one such neighbour as an additional omitted vertex, remove
all these neighbours from $U$ and trim to twelve. Repeat once
and trim to ten.

Omit the eleven original private neighbours, the two additional
reserved vertices and these last ten vertices. The original eleven
members of $S$ have exactly their private neighbours among the
omissions. After appending these eleven, the vertex $x$ chosen
at size fourteen has a unique remaining omitted neighbour. It may
itself be one of the first eleven appended vertices. The same
holds at the next step for the vertex chosen at size twelve.
We have obtained thirteen successive appends by diagonal ones.
The preceding argument handles the remaining ten. As each recovered
column is a true column on an induced subgraph of a solution,
the resulting graph coincides with that solution up to relabelling.
This proves necessity.

## Why the Gram check on 76 positions suffices

If step 4 holds, the diagonal gives the prescribed degrees 14
in the rectangular adjacency block $[B_0\ D_0]$. Its off-diagonal
row products are $2-(B_0)_{ij}$. Thus the corresponding 76 sign
columns have dot products 49 by
[the normalization identity](column_weights.md#general-bounds).
Every row in this family of sign columns has positive sum since
the original degrees are 14 and every appended position meets
at most 14 original positions. For the latter bound, use the
[rational completion](outer_triangles.md#a-rational-completion) of
the 76 adjacency columns and its
[diagonal inequality](seidel_completion.md#excluding-intermediate-degrees).
This construction uses just the degree and Gram equations on the
given positions.

The eleven specified rows of $D_0$ have weight one by the diagonal
condition. Their Gram columns are different, so these rows are
distinct coordinate vectors. Hence the
[76-column criterion](column_weights.md#an-equivalent-construction-on-76-columns)
applies and gives a graph with the prescribed columns. In that graph
each appending rule recovers a genuine omitted vertex, so the
reconstruction gives the graph up to relabelling.

The remaining existence question is to produce a 76-vertex graph
passing these tests, or show that none exists. The argument does
not assert that an arbitrary 76-vertex induced subgraph of a
solution would supply the eleven private neighbours.
