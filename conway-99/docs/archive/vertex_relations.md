# Equations at a few vertices

## Target on 30 December 2026

Keep the [locked statement](../../lean/Conway99/MathlibStatement.lean) and the [square space](square_correspondence.md) of dimension $m$ over $\mathbb Q$. The [trace test](edge_rank.md) gives $m\le741$ and is stopped by one case. Here the bound is sought by finding many independent equations. This note is on paper or numerical. **Nothing in it is proved in Lean, and no new bound is claimed.**

## Setting

Let $D$ be the 2079-dimensional space of symmetric matrices supported on nonadjacent pairs with opposite values on the diagonals of every square, and let $L(X)=AX+XA+X$. The square space is given in $D$ by the equations $L(X)_{xy}=0$ at the 4158 nonadjacent pairs. For a set $R$ of vertices let $g(R)$ be the rank of the equations with $x\in R$ or $y\in R$. Then
```math
m\le2079-g(R)
```
for every $R$. The number of these equations is $84|R|$ minus the number of nonadjacent pairs in $R$.

## Forced relations

Let $W$ be a skew matrix supported on $R\times R$ with row sums zero. The matrix $[A,W]$ is symmetric and supported on pairs meeting $R$. Since $A^2+A=12+2J$,
```math
L([A,W])=[A^2+A,W]=2[J,W]=0 .
```
So $[A,W]$ is a relation between the equations at $R$. These relations have dimension $\binom{|R|-1}2$.

More generally let $W$ be any skew matrix with row sums zero for which $[A,W]$ is supported, apart from edges and the diagonal, on pairs meeting $R$. Then $[A,W]$ is a relation in the same way. If $R$ contains the closed neighborhoods of two vertices $z$ and $z'$, this applies to
```math
W=(e_z-e_{z'})g^t-g(e_z-e_{z'})^t
```
for every vector $g$ with sum zero. So a set containing two full closed neighborhoods has many further relations, about one for each vertex outside $R$.

## How many vertices would be needed

Let $R$ have $\rho$ vertices and span $e$ edges, and suppose the only relations are the commutators with $W$ supported on $R\times R$. Then
```math
g(R)=84\rho-\binom\rho2+e-\binom{\rho-1}2 .
```
For $\rho=27$ this is $1592+e$. With $e=51$ it is 1643 and would give $m\le436$. The bound $m\le450$ needs $e\ge37$, or a few more vertices. The two closed neighborhoods of the ends of an edge have 27 vertices and span 51 edges. They cannot be used unchanged, because the wider commutators add about 72 relations and leave a bound near 510. Exchanging one or two vertices of one neighborhood for outer vertices removes most of these.

## Test on a known graph

[vertex_relations.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/vertex_relations.py) computes the relations for the graph with parameters $243,22,1,2$ in floating point.

| Set | Vertices | Equations | Relations | Commutators inside $R$ |
| --- | --- | --- | --- | --- |
| random | 8 | 1734 | 21 | 21 |
| random | 15 | 3203 | 91 | 91 |
| random | 22 | 4633 | 210 | 210 |
| random | 30 | 6202 | 406 | 406 |
| random | 40 | 8104 | 741 | 741 |
| closed neighborhood | 23 | 4840 | 232 | 231 |
| closed neighborhoods of an edge | 43 | 8640 | 1024 | 861 |
| the same with one vertex exchanged | 43 | 8639 | 883 | 861 |
| closed neighborhoods of a nonedge | 44 | 8838 | 1062 | 903 |

For the random sets only the inner commutators occur. For an edge the wider commutators raise the count to 1021 and for a nonedge to 1061, so 3 and 1 relations remain. An earlier version of this note suggested prisms as the source of the additional relations. That was wrong. Six triangles at each end of an edge, each forming a prism with its partner, give no relation beyond the inner commutators.

## Why this test is not evidence for 99 vertices

The same computation for the Gewirtz graph, with parameters $56,10,0,2$ and $L(X)=AX+XA+2X$, gives total rank 405 on 630 squares, so $m=225$. Five random sets were tried for each size, with arithmetic modulo 1000003.

| Vertices | 3 | 5 | 7 | 9 | 10 | 12 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Rank | 131 to 132 | 210 to 213 | 282 to 284 | 347 to 352 | 376 to 379 | 405 | 405 |
| Relations beyond commutators | 0 | 0 | 0 | 0 | 0 | 24 to 28 | 92 to 100 |

Only the commutators occur until the total rank is reached. So random vertices give independent equations whatever the value of $m$ is, and the agreement in the first table says nothing about the total rank for 99 vertices. The formula for $g(R)$ with $\rho=27$ is a restatement of the problem and **not a sign that $`m\le436`$ holds**.

## Obstacle

The case which stops the trace test has rank about 1338 for all equations together. In that case every set of 27 vertices with 51 inner edges would have about 305 relations besides the inner commutators. So a proof that there are few must exclude this case, and the known estimates do not. Also $m\le450$ needs 1629 independent equations on 2079 unknowns. An argument that uses only a small part of the graph cannot give that many.

The mixed space, on which $L$ vanishes, is the set of commutators $[A,W]$ with $W$ skew and of row sums zero. So a relation which becomes a solution of $L(N)=0$ after changing its entries on edges and the diagonal is a commutator up to such entries. For the other relations $L(N)$ cannot be removed in this way, and its values on the two diagonals of every square are equal. Only these involve the squares. The question is whether some set of about 27 vertices has few of them in every graph with parameters $99,14,1,2$.
