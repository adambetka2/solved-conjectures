# Alternating triples

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek the upper bound $m\le550$ on the [rational square dimension](square_correspondence.md). For the status of the unrestricted question see the [literature record](../literature_status.md#before-starting-work). Instead of a linear measurement on one solution, take two solutions at a time. The number of pairs of independent directions reaches the number of available triples near the desired threshold.

Let $M$ be the square space and let $Q\in\Lambda^2 M$, represented on pairs of unordered vertex pairs. For $X\wedge Y$ take $Q_{ij,kl}=X_{ij}Y_{kl}-Y_{ij}X_{kl}$. Define alternating triple coefficients
```math
 F(Q)_{ijk}=Q_{ij,ik}+Q_{jk,ji}+Q_{ki,kj}.
```
Every term is zero when at least two of $ij,jk,ki$ are edges. Thus there are at most
```math
 \binom{99}3-99\cdot84-231=148302
```
coordinates. Contraction with the all-ones vector gives a skew commutator up to sign, since all mixed solutions are centered. This commutator commutes with $A$, using $AX=-XA-X$ twice. Thus the contraction is supported on the two nonconstant blocks and has at most $\binom{54}2+\binom{44}2=2377$ dimensions. On arbitrary alternating triples with the indicated support, contraction is onto the whole $\binom{98}2=4753$ dimensional space of centered skew matrices. Indeed every missing triangle boundary is a sum of three allowed ones by adjoining a point nonadjacent to all three vertices. At most 45 points are excluded. All triangle boundaries span the centered skew matrices, by using a single base point.

Consequently, on paper,
```math
 \binom m2\le145926+\dim\ker F,\qquad
 \dim\ker F\le5598\quad\Longrightarrow\quad m\le550 .
```
No such kernel bound is assumed. The calculation uses the dimension of an exterior square, so the kernel consists of arbitrary sums of products. Ruling out vanishing on a single decomposable product would be insufficient.

For $Q\in\ker F$ put $`Z^{ij}_{kl}=Q_{ij,kl}`$. Then $Z^{ij}\in M$ and its entries vanish on the original square through $ij$. At every third vertex $k$ one has
```math
 Z^{ij}_{ik}-Z^{ij}_{jk}=-Q_{ik,jk}.
```
In particular both columns vanish at every neighbor of either $i$ or $j$. For any real such tensor, summing squares over all ordered triples gives
```math
 2\sum_{ij} ((Z^{ij})^2)_{ij}=\sum_{ij}((Z^{ij})^2)_{ii}.
```
The three squared norms in the triple equation agree by permuting the vertices. A bound on the correlation between the two columns is one place to seek control.
