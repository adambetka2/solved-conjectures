# Square transport energy

The target is [Conway, Problem 2](https://oeis.org/A248380/a248380.pdf). The [locked negation](../../lean/Conway99/TransportEnergy.lean) of [Conway99Problem](../../lean/Conway99/Statement.lean) would exclude every simple graph on 99 vertices with degree 14, one common neighbor on edges and two on distinct nonedges. See [the Mathlib equivalence](../../lean/Conway99/MathlibStatement.lean). [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameters with a question mark.

**Partial result.** The minimum nontrivial cut in the triangle multigraph of [square transport](../square_transport.md) is 36, conditional on existence of the graph. Every cyclic orientation disagrees across at least 36 links. Equality is proved for singleton cuts in the unsigned problem. There is no assumption on automorphisms.

## Which inverse and which sign

[42](../../../conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md) suggests computing the adjoint of the linearized map and testing its kernel. For a neighborhood of a real symmetric adjacency matrix $A$ in its orthogonal orbit, the derivative of the measurement with weight $P$ sends a skew matrix $X$ to $\mathop{\mathrm{tr}}([A,P]X)$ for symmetric $P$. The discrete calculation below tests the obstruction for integral weights. [3.A](../../../conjectures/solved/gromov-3a-controlled-curvature/PROOF.md) suggests looking for a nonzero sign transported consistently along paths and comparing it with a reversal.

There is a specific limitation to combining the two results. [Gromov.Controlled.inversion_without_subfreedom](../../../conjectures/solved/gromov-3a-controlled-curvature/lean/ControlledCurvature/Inversion.lean) exhibits generic inversion together with failure of the free-layer condition on the same manifold. Inversion alone gives no such sign. Nor does an arbitrary orthogonal orbit variation preserve a Boolean graph. The proofs below use the SRG identities. Neither smooth theorem supplies an additional hypothesis.

## Counting links

Each square $xuyv$ contributes one link from the triangle of $xu$ to the triangle of $vy$ and another for the other two sides. There are 12 squares through any edge and 36 links incident to a triangle. Retain multiplicities. An ordered circuit chooses one of four starting vertices and one of two directions. Thus each link has four ordered representatives. The Lean quantity is the ordered sum
```math
L(P)=\sum_{xuyv}(P_{xu}-P_{vy})^2 .
```
For an indicator of a triangle selection, this equals four times the number of crossing links. For a cyclic orientation, $P_{ij}=1$ when the edge points from $i$ to $j$ and zero otherwise. Then $L(P)$ equals four times the number of links whose two directions disagree in parallel order. For the skew sign matrix $2P-A$, the squared commutator norm is four times that for $P$.

[square_energy](../../lean/Conway99/SquareEnergy.lean) is named `Conway99.Transport.square_energy` in Lean. Suppose $P$ has integer entries, is zero off edges and has equal entries on the three successive directed edges of each oriented triangle. No condition compares the two senses of travel. Put $K=AP-PA$ and $R=\sum_{ij}K_{ij}^2$. Then $R=L(P)$.

Indeed $K$ vanishes on edges and on the diagonal. On a circuit put $p=P_{xu}-P_{vy}$ and $q=P_{uy}-P_{xv}$. The diagonal entry $K_{xy}$ is $q-p$. Each ordered nonedge has two such representations. The sum of $pq$ vanishes because rotation reduces it to a sum of products of two outgoing skew parts at a corner, up to sign. At the corner the directions from all triangles other than the first one cancel in pairs. Consequently $2R=\sum(q-p)^2=2L(P)$. This cancellation is global. The signed argument is from [Davis and Codex, §3](https://itsdavis.com/solved-conjectures/results/conway-99-transport/directed/). The [corner and diagonal counts](../../lean/Conway99/SquareSums.lean) use [the two common neighbors](../../lean/Conway99/SquareWeights.lean).

## Nonconstant vertex counts

For an unsigned selection write $d_i=\sum_jP_{ij}$. Each $d_i$ is even. Also $3\mid\sum_i d_i$ by counting triangles. [TriangleTrace](../../lean/Conway99/TriangleTrace.lean) uses $\mathop{\mathrm{tr}} P^3=\sum_i d_i$ and reduces modulo three. On an edge $xu$ compare the selections on $xv$ and $uy$ along its 12 squares. The sums on the two lists are $d_x-2P_{xu}$ and $d_u-2P_{xu}$. Hence
```math
 \sum_{xu} A_{xu}|d_x-d_u|\le L(P).
```
The sum is over ordered pairs. [EdgeVariation](../../lean/Conway99/EdgeVariation.lean) proves this and the cut bounds. For a vertex cut of smaller size $s$, the number of edges crossing is at least 14, 26 or 36 for $s=1$, $s=2$ or $3\le s\le49$, respectively. Use simplicity for $s\le8$ and the [internal edge bound](../../lean/Conway99/SignedTransport.lean) for the rest.

By [summing thresholds](../../lean/Conway99/LoadLevels.lean), $R<144$ implies $\max d-\min d<6$. A spread of two forces the two populations to be divisible by three. Their boundary would cost at least $4\cdot36$. At spread four the two lower sets at heights $\min d$ and $\min d+2$ each have size 1 or 98, since otherwise the total cost is at least $4(14+26)$. Their sizes sum to a multiple of three. They must therefore be 1 and 98. [load_pair](../../lean/Conway99/LoadPair.lean) leaves only $d=c\mathbf1+2f$ with $f=e_a-e_b$ for distinct $a,b$.

The two exceptional vertices can be excluded without assuming where the other triangles are. Set $\delta=A_{ab}$ and $\phi=Af-(2-\delta)f$. The entries at $a,b$ are $-2,2$ and all others lie between $-1$ and $1$. On a nonedge the absolute difference of entries is at most two except possibly between $a$ and $b$. For integral $z$ we have $2|z|\le2z^2$ and $4|z|\le2z^2+2$. [PairPotential](../../lean/Conway99/PairPotential.lean) bounds the exception by summing $2f_i^2 f_j^2$ over all ordered pairs. Skew symmetry gives
```math
2\phi^t K\mathbf1=\sum_{ij}(\phi_i-\phi_j)K_{ij}\le 2R+8.
```
But $K\mathbf1=2(A-14I)f$ and $A^2=12I-A+2J$. Thus [pair_current](../../lean/Conway99/TransportBound.lean) gives $\phi^t K\mathbf1=160+8\delta$, forcing $R\ge156$.

## Constant vertex counts and cyclic orientations

When the row and column sums of $P$ coincide and are constant, [ChangeLaw](../../lean/Conway99/ChangeLaw.lean) gives $AK+KA=-K$. The selection makes $K$ skew. For a cyclic orientation every row and column sum is seven and $P+P^t=A$, so $K$ is symmetric.

In the selection case, $K=0$ forces $d$ divisible by seven. Indeed $E=A+3J-3I$ satisfies $E^2=7(3I-A+137J)$. If $P$ commutes with $A$ and $J$, then $EP$ has square zero modulo seven, while $\mathop{\mathrm{tr}}(EP)=396d$. Since $d$ is even and $0\le d\le14$, only the empty and full selections are possible. See [load_seven](../../lean/Conway99/UniformTrace.lean). In the orientation case, $K=0$ would make every square parallel by the sum of squares. This contradicts [square_defects](../../lean/Conway99/ParallelSquares.lean) with no exceptions. See also [signed transport](signed_transport.md) and [the earlier obstruction](https://github.com/harrisonpedrero/conway-99-graph/blob/main/proofs/04_orientations_and_partitions.md).

The following integral estimate finishes both cases.

## Integral exchange law

[exchange_energy](../../lean/Conway99/ExchangeEnergy.lean) proves $R\ge144$ for any nonzero integral symmetric or skew $K$ vanishing on edges and the diagonal and satisfying $AK+KA=-K$.

The row sums form a vector with eigenvalue $-15$, so the maximum absolute entry shows they vanish. Each row has even squared norm. Moreover $R$ is a multiple of four. Taking the Frobenius product of the exchange law with $K$ expresses $-R$ as twice the sum of the adjacency quadratic forms on the rows, each even.

Suppose $R\le140$. Let $S$ be the set of nonzero rows and $m=|S|\le70$. Each row $w$ is supported in $S$, has sum zero, and $Aw$ vanishes outside $S$. For a row of least positive support size $r$, each target of the row has at most $m-r-1$ neighbors in $S$. Its other neighbors each see an opposite-sign target, and each such target covers at most two of them. Applying this to both signs gives $m\ge15$. See [RowCoverage](../../lean/Conway99/RowCoverage.lean).

For a set $T$ of $t$ vertices write $d_T=A\mathbf1_T$ and $e_T=\mathbf1_T^td_T$. Then
```math
 \sum d_T=14t,\qquad \sum d_T^2=12t+2t^2-e_T .
```
No vertex outside $S$ sees exactly one point of a row support. Thus $m\ge16t-2t^2$ by summing $2d_T-d_T^2$. If $T\subseteq S$ and no outside vertex sees one or two points, summing $3d_T-d_T^2$ gives
```math
 2m\ge30t-2t^2+e_T,\qquad 2m\ge32t-2t^2-e_T .
```
The second bound uses $3d_T-d_T^2\le2d_T$ on $T$. For support size three the hypothesis holds since a zero sum of two nonzero entries would leave the third entry zero.

For a row with entries $0,\pm1$ and $j$ of each sign, let $p,n$ be the numbers of neighbors in the two sign sets. The expression $3p+3n-p^2-n^2-4pn$ is at most two, is nonpositive outside $S$ and is at most $2(p+n)$ on the support. Combining these estimates with the moments gives $4m\ge124j-24j^2$. [SupportMoments](../../lean/Conway99/SupportMoments.lean) and [SmallRows](../../lean/Conway99/SmallRows.lean) imply that for $m\le37$ each nonzero row has squared norm two or at least eight, and for $m\le17$ at least ten.

Let $u$ count rows of squared norm two and let $H$ be the union of their target pairs, with $k=|H|$. In each pair the two exterior neighborhoods coincide. Thus each target has at least 12 neighbors in $S$. Transposition preserves squared entries, so the rows in $H$ contribute at least $2u$. Counting the remaining rows gives
```math
  R\ge 4m-2u,\qquad R\ge 4(m-k),\qquad R\ge 2(m-k)+2u .
```
In particular $m\le k+35$ and $3m\le k+140$.

[TargetBounds](../../lean/Conway99/TargetBounds.lean) and [TargetPairs](../../lean/Conway99/TargetPairs.lean) imply $k\le2$ or $(k,m)=(3,38)$. The estimates used are as follows.

* For $3\le k\le4$ we have $m<40$. No vertex outside $S$ sees exactly two members of $H$. Otherwise these two form one pair and a missed target belongs to another disjoint pair. With $p,n$ counting neighbors in the two pairs, $2p-p^2+2n-n^2-pn\le\mathbf1_S$. Its sum gives $m\ge40$. Apply both bounds for $3d_H-d_H^2$.
* For $5\le k\le7$, no exterior vertex sees just one target. The two bounds for $3d_H-d_H^2$ now each cost at most $\sum_{x\notin S}d_H(x)\le2k$ extra. Adding gives $4m\ge54k-4k^2$.
* For $8\le k\le14$ use $a=3$, and for $15\le k\le20$ use $a=4$ in $a(a-1)m\ge(24a-22)k-2k^2$. This follows from $(d_H-a)(d_H-a+1)\ge0$ on $S$.
* Summing $(d_S-8)^2+\mathbf1_S d_S$ gives $28k\le2m^2-212m+6336$, hence $k\le54$. For $21\le k\le54$, Cauchy–Schwarz on $d_H$ over $S$ gives $72k\le m(k+6)$, contrary to $3m\le k+140$.

If $k\le2$ then $m\le37$. When $u>0$ the same pair serves every row of squared norm two. At least 24 other rows see precisely one of the pair, which violates the budget of 140. When $u=0$ the lower bound of eight per nonzero row gives $m\le17$, then the lower bound of ten gives $m\le14$, also impossible. See [ResidualGap](../../lean/Conway99/ResidualGap.lean).

If $(k,m)=(3,38)$ the budget forces equality in the target contribution. Hence only rows of squared norm two touch $H$, so $K\mathbf1_H=0$. The exchange law gives $Kd_H=0$. Each target therefore has a partner with the same internal degree, forcing all three degrees equal. The two bounds for $3d_H-d_H^2$ give $2\le e_H\le4$. Yet $e_H$ must be divisible by both two and three. This is the last contradiction in [TargetBalance](../../lean/Conway99/TargetBalance.lean).

## Verification and remaining question

[cut_bound and reversal_bound](../../lean/Conway99/TransportBound.lean) give the two lower bounds. [single_cut](../../lean/Conway99/TriangleCut.lean) attains the unsigned one by using $(p-q)^2\le p+q$ for binary values and counting the 12 squares through each side of a single triangle. The results are in the Conway99 library glob. A reviewer who had not seen the proofs translated the statements and checked the quantifiers and the factor of four. Each of the following seven declarations reported only the three standard axioms. The kernel accepted their joint export.

```sh
lake build +Conway99.TriangleCut
lake env lean --stdin <<'LEAN'
import Conway99.TriangleCut
#print axioms Conway99.Transport.exchange_energy
#print axioms Conway99.Transport.square_energy
#print axioms Conway99.Transport.unsigned_bound
#print axioms Conway99.Transport.signed_bound
#print axioms Conway99.Transport.cut_bound
#print axioms Conway99.Transport.reversal_bound
#print axioms Conway99.Transport.single_cut
LEAN
lake env leanexport Conway99.TriangleCut -- \
  Conway99.Transport.exchange_energy \
  Conway99.Transport.square_energy \
  Conway99.Transport.unsigned_bound \
  Conway99.Transport.signed_bound \
  Conway99.Transport.cut_bound \
  Conway99.Transport.reversal_bound \
  Conway99.Transport.single_cut > /tmp/transport_energy.export
lake env leanchecker-paranoid --from-export /tmp/transport_energy.export
```

A contradiction would follow from a cyclic orientation with fewer than 36 disagreeing links in every putative graph. The bounds above do not construct such an orientation. The full nonexistence target remains open.
