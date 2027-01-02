# Ternary rank of the triangle incidence matrix

Let $G$ have parameters $(99,14,1,2)$, as in [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf). Let $B$ be the $231$ by $99$ matrix over $\mathbb F_3$ with $B_{L,y}=1$ for $y\in L$ and zero otherwise, where $L$ runs through all triangles. Then
```math
\mathop{\mathrm{rank}} B\ge 89.
```
This is [Conway99.Ternary.incidence_rank](../../lean/Conway99/LabelDimension.lean). It uses no automorphism hypothesis. The motivation for studying the kernel is the question on ternary representations in [Djematene's work on the 243-vertex graphs](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex).

Write $K=\ker B$. Fix an arbitrary vertex $x$, and write $W$ for the subspace of $K$ vanishing on $x$ and its 14 neighbors. We show that $\dim W\le3$. On the seven triangles through $x$, the label of $x$ and one other label per triangle determine all 15 labels. Thus $\dim K\le 3+8=11$. We then exclude equality.

## Support

Take $0\ne c\in W$. Use the [two moment identities](ternary_labels.md), writing $n_i$ for the class sizes, $w_i$ for the numbers of monochromatic triangles of color $i$, and $m_i=3w_i-n_i$. The equation for $(A-3I)(v_1-v_2)$ at $x$ gives $n_1=n_2=n$. The second moment gives $3h_1=7m_1$, so $m_1\ge0$ and $3\mid n$. Put $a=n_0=99-2n$. The first moment gives $m_0\ge6(a-n)$. The inequality
```math
9u^TAu\le27u^Tu+(\mathbf1^Tu)^2
```
follows by expanding the squared norm of $27u-9Au+(\mathbf1^Tu)\mathbf1$ using $A^2+A-12I=2J$. Applying it to the indicator of class 0 gives $18m_0\le a^2+9a$. Consequently $(99-a)(a-54)\le0$. Since $a<99$, we have $a\le54$ and $n\ge24$. Every nonzero element of $W$ has at least 48 nonzero entries. See [star_weight](../../lean/Conway99/StarWeight.lean).

We improve this to **54**. Write $d=v_0$ for the shift on the zero class extended by zero. The only case below 54 is $a=51,n=24$. In this case $m_0\ge162$ and $9h_0=21m_0+1458$. At $x$ we have $d=6$. On the 14 neighbors of $x$, called parents, $d$ sums to 36 by the residual identity. It thus sums to $m_0-42$ on the other 36 zeros. Apply $d^2\ge5d-6$ on parents and $d^2\ge7d-12$ on those 36 zeros. This gives
```math
 h_0\ge36+96+7(m_0-42)-432=7m_0-594.
```
Comparison gives equality and $m_0=162$. The shift on the parents takes the values 2 and 3 with multiplicities 6 and 8. On the other zeros its values are 3 and 4 with multiplicities 24 and 12. Both nonzero colors have zero shift everywhere, so $Ad=3d+18\mathbf1$. See [StarBands](../../lean/Conway99/StarBands.lean).

Partition the zero class in cyclic order into the root, parents of shift 2, outer zeros of shift 4, outer zeros of shift 3, and parents of shift 3. Use $P_2,Y,L,P_3$ for the last four indicators. Then $Y=d-3u_0+P_2-3\mathbf1_x$. On the zero class, $Au_0=2d+2$, so
```math
 AY=12-3d+AP_2-3(P_2+P_3).
```
Every vertex in $P_2$ or $L$ thus sees at least three vertices in $Y$. Every vertex in $P_3$ has eight zero neighbors including the root and a single parent, and sees at most one vertex in $Y$. Thus at least five neighbors belong to $L$. There are at least
```math
 14+6\cdot3+24\cdot3+8\cdot5=144
```
edges between consecutive classes. Every such edge lies on one all-zero triangle. There are $(162+51)/3=71$ of these, each giving at most two edges since the five-cycle is triangle-free. This gives the contradiction $144\le142$. See [pentagon_cut](../../lean/Conway99/PentagonCut.lean) and [ShortWord.impossible](../../lean/Conway99/StarCut.lean).

For an upper bound, each outer zero has at least two all-zero triangles through its two parents. Thus $m_0\ge6+2(84-2n)$ and $m_1\ge14n-420$. Applying $d'^2\ge5d'-6$ to the shift $d'$ on color one gives $7m_1=3h_1\ge15m_1-18n$. Hence $94n\le3360$. Since $3\mid n$, the only possible nonzero weights in $W$ are $54,60,66$. See [supported_weight, weight_six and upper_weight](../../lean/Conway99/SupportGap.lean).

## Directions

At each vertex $y$ let $`f_y\in W^*`$ be evaluation at $y$. Call $y$ active if $f_y\ne0$. All active vertices are among the 84 outer vertices, those outside the closed neighborhood of $x$. Two active vertices have the same direction when $f_z=\pm f_y$. An outer vertex $y$ has two parents, its two common neighbors with $x$. Each parent gives a distinct partner of $y$, the third vertex of the triangle on that edge. Both partners are outer and have mark $-f_y$. Partnerships are symmetric. Counting them in both directions gives equal numbers of occurrences of each sign. Every active direction has even size at least four. See [StarDirections](../../lean/Conway99/StarDirections.lean).

Suppose $\dim W\ge4$. Impose $j$ equations on words of $W$. If the resulting space has size $N$, each of its active coordinates is nonzero on $2N/3$ words. Double counting the total weight gives at least $81(1-1/N)$ remaining active vertices. For $j=0,1,2$ this gives at least $80,78,72$, respectively. One equation can kill any direction, so directions have size at most six. See [shortened](../../lean/Conway99/StarLabels.lean).

Some active vertex has no inactive outer neighbors since $4\cdot14<80$. Its two parents are its only inactive neighbors. Thus it sees at most two vertices of opposite mark, paired with those parents on triangles, and at most two of the same mark by the size bound. It lies on a triangle in three different active directions. Two equations kill all three, so equality holds in $84\ge72+3\cdot4$. Every outer vertex is active. The argument now applies at every outer vertex, so every direction has size four. See [MixedLines](../../lean/Conway99/MixedLines.lean) and [RayCounts](../../lean/Conway99/RayCounts.lean).

Each weight is then a multiple of four and of six, hence at least 60 for a nonzero word. The average over nonzero words is at most $56\cdot81/80<60$. This proves [star_dimension](../../lean/Conway99/TernaryRank.lean) by the count in [DirectionCount](../../lean/Conway99/DirectionCount.lean).

## Excluding dimension eleven

Suppose $\dim K\ge11$. Then $\dim W=3$ for every $x$. Moreover any assignment at $x$ and its neighbors that sums to zero on the seven triangles extends to an element of $K$. Indeed, evaluation on $x$ and one parent per pair has kernel $W$, hence rank eight. In particular with $x$ labeled zero, the seven parent pairs are independent axes with opposite signs. See [FreeAxes](../../lean/Conway99/FreeAxes.lean).

Write $N$ for the active count and $I=84-N$. The weight average gives $N\ge78$. Since $N$ is even and each inactive outer vertex has two different inactive outer partners, $I=0,4,6$. For each of the 26 nonzero words $t$ and each of the 26 nonzero marks $l$ set
```math
 k_t=(\mathop{\mathrm{wt}}(t)-54)/6,\quad S=\sum_t k_t,\quad
 u_l=\sum_{t:l(t)=0}k_t,\quad a_l=\#\{y:f_y=l\}.
```
Every mark is nonzero on 18 words. Of the eight words killed by $l$, six detect any mark other than $0,l,-l$. Hence
```math
 S=3N-234,\qquad 2a_l=N-72-u_l.
```
Any two words independent over $\mathbb F_3$ are killed by exactly two nonzero marks. Since $k_t=k_{-t}$, double counting gives
```math
 \sum_{l:l(t)=0}u_l=2S+12k_t,\qquad \sum_lu_l=8S,\qquad
 \sum_lu_l^2=2S^2+12\sum_t k_t^2.
```
See [PlaneCounts](../../lean/Conway99/PlaneCounts.lean), [WeightPlane](../../lean/Conway99/WeightPlane.lean) and [PlaneMoments](../../lean/Conway99/PlaneMoments.lean).

### Inactive outer vertices

If $I>0$, there are strictly more than $I(13-I)$ edges from inactive outer vertices to active vertices. Each has twelve outer neighbors and at most $I-1$ inactive ones. The two partners of any one of them are nonadjacent. For an active $y$ let $b_y$ count its inactive outer neighbors. On triangles through $y$ each of these and the two parents pairs with an opposite mark. Thus $y$ has $2+b_y$ opposite neighbors. Two different vertices of mark $l$ have at most two common neighbors, so $2+b_y+b_z\le a_l$. When $a_l=2,3$ the sum of $b_y$ on that mark is at most $0,1$ respectively. When $a_l=4$ the sum is at most three unless all four $b_y$ equal one. See [InactiveSites](../../lean/Conway99/InactiveSites.lean) and [ContactBounds](../../lean/Conway99/ContactBounds.lean).

If $I=6$ then $S=0$ and all $a_l=3$. This allows at most 26 edges, too few. If $I=4$ then $S=6$ and $2a_l=8-u_l$. A nonempty mark has at least two vertices, hence $2\le a_l\le4$ and $u_l\le4$. The sum through $t$ forces $k_t\le1$. Consequently $\sum_l u_l=48$ and $\sum_l u_l^2=144$. Unless the exception for four vertices occurs, the number of edges is at most
```math
 \sum_l (a_l-1)(a_l-2)/2=\sum_l(u_l^2-10u_l+24)/8=36,
```
again too few. See [PlaneGap](../../lean/Conway99/PlaneGap.lean) and [ContactLimit](../../lean/Conway99/ContactLimit.lean).

In the exception, every two vertices of mark $l$ see at least two common vertices of mark $-l$, so their inactive outer neighbors are different. They cover all four inactive outer vertices. Take any $c\in K$ vanishing on all parents of vertices of mark $l$. If $c$ vanishes at one of the four inactive sites, its neighbor $y$ of mark $l$ sees three vertices with label $-c(y)$ among the four of mark $-l$. The two partners of any other vertex with mark $l$ meet those three. Thus $c$ is constant on mark $l$, and opposite on mark $-l$. It vanishes on all four inactive sites by the triangle equations. See [ContactCover](../../lean/Conway99/ContactCover.lean).

The four inactive sites form a cycle of partnerships. The four parents on its edges have alternating sum zero for each $c\in K$. Adjacent edges use different axes. By independence, opposite edges therefore use opposite ends of one axis. Each site has one parent on each of the two axes. A vertex of mark $l$ touching an inactive site cannot have a parent on either axis. Sharing a parent would make it the inactive partner. The opposite parent already shares two neighbors with the site, namely its mate and another inactive site. Choose $c$ zero at $x$, supported on those two axes among the parents, vanishing on one inactive site but nonzero on at least one axis. This is possible by imposing one equation on two independent labels. Vanishing on all four sites would force zero on both axes. See [CornerAxes](../../lean/Conway99/CornerAxes.lean) and [CornerSeparation](../../lean/Conway99/CornerSeparation.lean).

### All outer vertices active

Now $I=0$ at every root. Here $S=18$ and $2a_l=12-u_l$. Suppose no $a_l$ equals three. If $k_t=2$ then $t$ has 18 outer zeros. For each mark there, $u_l\ge4$ owing to $t,-t$, so $a_l$ is two or four. These 18 vertices must be a union of directions of sizes four or eight, impossible. Thus $k_t\le1$. Then $\sum u_l=144$ and $\sum u_l^2=864$. Since each $u_l$ is even and different from six, this contradicts
```math
 0\le\sum_l (u_l-4)(u_l-8)=-32.
```
This forces a mark of multiplicity three by [full_three](../../lean/Conway99/PlaneGap.lean).

A triple of distinct vertices whose sum is zero for every label in $K$ is a triangle. Otherwise take a common neighbor of two nonadjacent vertices as root. The third vertex vanishes on $W$ and must belong to the closed neighborhood. Isolating either of the first two axes forces the third vertex to be the mate on that axis, impossible. See [LabelTriples](../../lean/Conway99/LabelTriples.lean).

For the mark of multiplicity three, the partnership graph on three vertices of each sign is a six-cycle. Write $p_i$ for the parent on the edge from $y_i$ to $y_{i+1}$, with indices modulo six. Consecutive parents are on different axes. Parents two positions apart cannot coincide, as that repeats a pair of parents on two distinct outer vertices. If they were mates, then
```math
 c(y_i)+c(y_{i+3})=-c(p_i)+c(p_{i+1})-c(p_{i+2})
```
would be the negative of the label on the mate of $p_{i+1}$ for every $c$. The preceding paragraph gives a third partner at $y_i$, impossible. Thus the even parents use three distinct axes, as do the odd parents. The alternating sum of all six parent labels vanishes. Isolating one axis at a time gives $p_i=p_{i+3}$. This again repeats a pair of parents. See [TipLinks](../../lean/Conway99/TipLinks.lean), [TipCycle](../../lean/Conway99/TipCycle.lean) and [label_dimension](../../lean/Conway99/LabelDimension.lean).

## Checks and scope

The constants lie in $K$. These arguments leave $1\le\dim K\le10$ and do not decide existence.

```sh
lake build +Conway99.LabelDimension
lake env lean --stdin <<'LEAN'
import Conway99.LabelDimension
#print axioms Conway99.Ternary.pentagon_cut
#print axioms Conway99.Ternary.supported_weight
#print axioms Conway99.Ternary.upper_weight
#print axioms Conway99.Ternary.weight_six
#print axioms Conway99.Ternary.star_dimension
#print axioms Conway99.Ternary.label_dimension
#print axioms Conway99.Ternary.incidence_rank
#print axioms Conway99.Ternary.gram_rank
LEAN
lake env leanexport Conway99.LabelDimension -- \
  Conway99.Ternary.pentagon_cut \
  Conway99.Ternary.supported_weight \
  Conway99.Ternary.upper_weight \
  Conway99.Ternary.weight_six \
  Conway99.Ternary.star_dimension \
  Conway99.Ternary.label_dimension \
  Conway99.Ternary.incidence_rank \
  Conway99.Ternary.gram_rank > label_dimension.export
lake env leanchecker-paranoid --from-export label_dimension.export
```

The declarations reported only propext, Classical.choice and Quot.sound. The default kernel accepted a joint export including these declarations and the rank identity. A fresh reader checked the statements and definitions against the source question and the recorded claims without seeing the Lean proofs.
