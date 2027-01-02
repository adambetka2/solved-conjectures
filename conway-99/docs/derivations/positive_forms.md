# Positive forms

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](fringe_equations.md) · [Next](local_systems.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Low ranks on the positive eigenspace

We can also leave part of the positive block unchecked in [(O2)](fringe_equations.md#testing-the-equations-on-39-vertices). The relevant question is a version of the [Strong Arnold Property](https://arxiv.org/abs/1301.6616), which asks whether there is a nonzero symmetric matrix supported on nonedges and killed by a given matrix. Here we first study the low ranks. This requires a different argument at $3$ because an eigenvector can have disconnected support.

Use the same exterior $O$ of a triangle $T$. A prism consists of two disjoint triangles joined by a perfect matching. The three tips of its matching edges are their third triangle vertices.

**Theorem on paper.** Suppose $Y$ is a nonzero complex symmetric matrix with image in $E^o$, zero on the diagonal and edges, of rank at most three. The graph induced by its nonzero rows has four or five components. At least three components are prisms with the same three tips. The components have the same weighted contacts outside them, in the sense of (O4) below. If there are five then all five are prisms with the same three tips. The tips form a triangle in six grids, and $T$ is a parallel line to that triangle in the sixth grid.

### The common exterior weights

As in the [small rank argument](fringe_equations.md#testing-the-equations-on-39-vertices), represent the entries of $Y$ by a spanning family $z_i$ in a nondegenerate symmetric space of dimension $\mathop{\mathrm{rank}}Y$. We have $\sum_{j\sim i}z_j=3z_i$ by pairing against every $z_k$. Along an edge with both ends nonzero the vectors are proportional by isotropy. Thus on each component $D$ of the support they have the form $z_i=a_i v_D$. The component supports an eigenvector at three. There must be at least two components, since otherwise the $z_i$ would span just an isotropic line. In fact there are at least four. The $z_i$ sum to zero. To apply this observation we first normalize the coefficients.

Each component has largest eigenvalue exactly three. If one had a larger value, take a linear combination of nonnegative top eigenvectors of it and any other component with total sum zero. Its adjacency quotient exceeds three by anticompleteness. The same positivity and simplicity argument as [for an anticomplete pair](vertex_families.md#an-exclusion-for-every-graph) allows us to take every $a_i>0$ on $D$, normalized to sum one. Extend the coefficient vector $a_D$ by zero. Every difference $a_D-a_{D'}$ is centered and has quotient three, so belongs to $E$. Hence the following vector is common to all the components.
```math
 w=(A-3I)a_D,\qquad
 w\ge0,\quad \mathbf1^t w=11,\quad
 w^t w=2,\quad (A+4I)w=2\mathbf1 . \tag{O4}
```
The norm follows from $(A-3I)^2=21I-7A+2J$. The sum of the $v_D$ is zero. In dimension three they therefore need at least four terms to span. In dimension two the isotropic vectors lie on two lines, and each line needs at least two nonzero terms. Dimension one is impossible.

The vector $w$ vanishes on the components and on $T$. Its sums on $U,O$ are respectively six and five, since each exterior vertex has six neighbors in $U$. If $N$ is the total size of the components, Cauchy's inequality gives
```math
 2\ \ge\ 6^2/36+5^2/(60-N),\qquad N\le35.
```
No component has fewer than six vertices. To see this, write $n=|D|$ and normalize temporarily by making the largest coordinate one, at $x$. If all degrees are at most three the component is cubic. Otherwise a maximum can be chosen with degree $d\ge4$, since at a degree-three maximum all the neighbors attain the maximum as well. Write $b_j$ for the entries at the $d$ neighbors, $s$ for the sum at the other $n-1-d$ vertices. Then
```math
 \sum b_j=3,\qquad
 9=d+\sum_{j\text{ paired}} b_j+\sum_{p\notin N[x],\,p\in D}l_p a'_p
 \ \le\ d+3+2s . \tag{O5}
```
Here $a'$ is the temporary normalization, the paired neighbors are the ends of the matching in this neighborhood, and $l_p$ counts contacts with it. As $s\le n-1-d$, this rules out $n<6$. For $n=6$ equality would require $d=4$ and a maximum at the one remaining point of degree at most two. A cubic component has size at least six since $K_4$ is impossible. At order six it is a prism. A cubic triangle-free graph on six vertices would have the three neighbors of a point each seeing both remaining vertices, violating the common neighbor bound. In the presence of a triangle each of the other three vertices can see at most one point of it, forcing the prism. In particular there are at most five components.

### Why some component has at most seven vertices

For a component of size $n$ and degrees $d_i$ set $L=\sum_i(d_i-1)^2$. Count the $14n-\sum d_i$ outside incidences and subtract the number of pairs of incidences at the same outside point. A pair of vertices of $D$ has two common neighbors except for the loss of one on each edge. Removing internal witnesses gives
```math
 |\mathop{\mathrm{supp}}w|\ \ge\ 14n-\sum d_i-
 \left(n(n-1)-\tfrac12\sum d_i^2\right)
 =14n-n(n-1)-\tfrac n2+\tfrac L2 . \tag{O6}
```
If the smallest component has size eight, the support has at most $99-3-4\cdot8=64$ points. Thus $L\le24$ there. But $\sum(d_i-1)a_i=2$ in the sum-one normalization, so $`\|a_D\|^2\ge1/6`$. The cubic case has $L=32$. Otherwise use (O5) with $4\le d\le5$. We show that $`\|a_D\|^2<1/6`$.

We may take $s<2$, since for $s\ge2$ the largest normalized entry is at most $1/6$ and equality in the norm estimate requires all eight entries to equal $1/6$. Each $b_j$ is in $[1/3,1]$ and a paired pair has both entries at least $1/2$ by its two equations. At a remaining vertex of weight $c$ we have $3c\le2+s-c$. Thus the sum of the squares of the remaining entries is at most
```math
 H(s)=\big((2+s)^2+(3s-2)^2\big)/16,
```
by filling one coordinate up to $(2+s)/4$ first. Here $s\ge2/3$ by (O5), since when $d=5$ at least one entry of size $1/3$ or more is unpaired. The following bounds use $b^2\le(1+l)b-l$ for $l\le b\le1$.

| Range | Upper bound on $\sum b_j^2$ | Reason |
|---|---:|---|
| $2/3\le s<1$ | $19/9$ | Necessarily $d=5$ with four paired entries by (O5). Use $l=1/2$ on the four and $b^2-3b/2\le-7/18$ on the fifth. |
| $1\le s<3/2$ | $5/2$ | For $d=4$ all are paired by (O5). For $d=5$ use $l=1/3$. |
| $3/2\le s<2$ | $8/3$ | Use $l=1/3$. |

For each listed upper bound $B$, the concave quadratic $(4+s)^2-6(1+B+H(s))$ is positive at both endpoints of its interval. Dividing by $(4+s)^2$ gives the strict norm inequality. This excludes minimum size eight. The bound $N\le35$ already excludes larger minima.

### The order-seven restriction

We prove that order seven cannot be the minimum. The following small-order argument uses the eigenvector equation and the matching among the neighbors. Suppose a component has order seven. It cannot be cubic. Use (O5).

For $d=6$ the neighbors must all be paired. The center and leaves have weights $2,1$ in units of $1/8$. The outside neighbors of the center see no leaves. Outside the component the leaves have twelve contacts each. Each of the twelve pairs of leaves from different matched pairs shares one outside neighbor. No outside point can see more than two leaves by its common neighbors with the center. Thus $w$ has twenty entries of size $2/8$ and forty-eight entries of size $1/8$.

For $d=5$ the remaining point has weight at most $2/3$ and the paired sum is at most $8/3$. Equality is needed in both bounds in (O5). The remaining point would have to see two neighbors of weight one. Neither could attain one since its own neighbor sum is at most $1+1+2/3$.

Let $d=4$. Write $p,q$ also for the weights of the two remaining vertices, with $p+q=s$. We have $s<2$. Otherwise both must attain one, be adjacent and each see two vertices of weight one in the neighborhood. At least three such neighbors are needed since a pair cannot share two neighbors in addition to the center. Their weights already sum to three with a fourth positive weight left.

We first show that the matching on the four neighbors is perfect. Otherwise, writing $P$ for the paired sum, we have $P\le2$ and $l_p p+l_q q=5-P\ge3$. Consequently the two remaining points are adjacent, since otherwise both are at most $2/3$. Also $l_p=l_q=2$ by $s<2$. There must be one paired pair since $5-2s>1$. The sum of the two remaining vertex equations says that the total weight of the four contacts, counted with repetition, is $2s$. If all four are distinct, $2s=3$, giving $P=2$. A paired vertex of weight one then needs its own contact of weight one, impossible as $p,q<1$ by their two equations and $s<2$.

Thus one neighbor of weight $b$ receives two contacts and another of weight $b_0$ receives none. The former cannot be paired with either singly contacted neighbor, since a paired pair has the center as its only common neighbor. Nor can it be paired with the uncontacted neighbor, since $3b=1+b_0+s$, $3b_0=1+b$ would give $b=1/2+3s/8>1$ for $s\ge3/2$. Hence
```math
 b=(1+s)/3,\qquad 2s=3+b-b_0,\qquad b_0=(10-5s)/3 .
```
If the uncontacted neighbor is paired then $b_0\ge1/2$ gives $s\le17/10$, whereas $P\le1+1/2$ by adding the two paired equations, giving $s\ge7/4$. If unpaired, $b_0=1/3$ gives $s=9/5$ while $P=1+s/2=5-2s$ gives $s=8/5$. This proves the matching assertion.

For the perfect matching let $J_0$ be its permutation matrix, and $\alpha,\beta$ the two zero-one contact columns. Neither column uses both ends of a matched pair. Solving on the matching gives
```math
 b=\tfrac12\mathbf1+\tfrac18(3I+J_0)(p\alpha+q\beta),
 \quad l_p p+l_q q=2 .
```
Here $b$ now denotes the whole neighbor vector. With $\epsilon$ indicating adjacency of the remaining pair, put $t=\epsilon+\alpha^t(3I+J_0)\beta/8$. The last two equations of the eigenvector give
```math
 (3-3l_p/8)p-tq=l_p/2,\qquad
 (3-3l_q/8)q-tp=l_q/2 .
```
If $\epsilon=1$, the edge count is at most ten by the bound three on the average degree. Thus $l_p+l_q\le3$, with equality necessary since $p,q<1$. Substituting $l_p=2,l_q=1$ after relabeling and eliminating $2p+q=2$ gives $(2t+1)^2=95/8$, impossible over the rationals. If $\epsilon=0$ then $p\le l_p/3,q\le l_q/3$, so $l_p=l_q=2$. The equations give $p=q=1/2$ and $t=1/4$. This forces disjoint contact columns since each meets each matched pair once. The weights on the center, the four neighbors and the two remaining points are therefore $4,3,2$ respectively in units of $1/20$.

### Using the other components

Suppose now that seven is the minimum. If the center has degree six, $|\mathop{\mathrm{supp}}w|=68$ leaves just 28 vertices after excluding $T$. All four components have order seven and must have this same type since the other weights would give multiples of $1/20$ instead of $1/8$. Take a common neighbor $u$ of two centers. In units of $1/8$ it has weight two. If it sees $h\ge2$ centers it sees $8-h$ vertices in the components, counting two leaves in each remaining component. It sees at most one more zero, on $T$. Thus it has at least $5+h$ positive neighbors. Their weights sum to eight by (O4), so at most one has weight two. But at each center the six leaves are matched, and $u$ must be matched to another outside neighbor of that center, of weight two. The same edge cannot serve two centers. This is a contradiction.

It remains to consider the weights $4,3,2$ in units of $1/20$. The degrees are $4,3,2$ respectively. Formula (O6) gives $|\mathop{\mathrm{supp}}w|\ge66$. In fact $L=27$ here, and all positive entries of $w$ are integers of size at least two in these units. Each of the four neighbors of the center has eleven outside incidences, of which at least eight are single contacts with the component. To check this, at a vertex $i$ there are at most
```math
 2(n-1)-d_i-\sum_{j\sim i,\,j\in D}(d_j-1)
```
outside occurrences of pairs with another vertex of $D$. This counts common neighbors and removes internal witnesses. Subtracting from $14-d_i$ gives the lower bound
```math
 16-2n+\sum_{j\sim i,\,j\in D}(d_j-1) \tag{O7}
```
on the single contacts. In particular at least 32 entries of $w$ equal three.

A component of order eight alongside this one is impossible. By (O7) each of its weights occurs singly, since a vertex with only leaf neighbors would make the component a star, whose largest eigenvalue would be $\sqrt7$. Its weights are therefore integers at least two. To supply the 32 entries of size three requires at least three vertices of weight three since each has at most fourteen neighbors. The total weight twenty now forces four threes and four twos. A vertex of weight two has either three neighbors of weight two or two of weight three. Consequently the latter pattern holds at every such vertex by connectedness. There would be eight edges across the two weights. Each vertex of weight three has either zero or three neighbors of weight two, impossible.

At most $99-66-3=30$ vertices are available. So at least three components have order seven with the indicated weights. Within one, two neighbors of the center that are not paired and have different contacts among the two remaining points share only the center internally. Their second common neighbor $u$ has weight at least six. In each of the three components $u$ must see at least two nonadjacent points. Indeed a contact at the center is single, as the center already has all its common neighbors internally with every other point. Apart from the center, an adjacent pair has weight sum at most five. In the matching of $N(u)$ the three components therefore occupy at least six places, counting one place per matched pair. A fourth component must occupy a place too, so each of the first three uses exactly two.

If all four components have order seven, this already requires eight places. Otherwise their orders are $7,7,7,9$ and $|\mathop{\mathrm{supp}}w|=66$. Thus (O6) is an equality at each of the three smaller components. No outside point can have three or more contacts with one of them, since such a point gives strict inequality when subtracting pairs. So $u$ has exactly two contacts with each, both of weight three, and itself has weight six. The mates in $N(u)$ of these six contacts are distinct and outside the respective components. Each has weight at least three by (O4) at that component. But (O4) at $u$ gives total neighbor weight $40-4\cdot6=16<18$. This excludes minimum order seven.

### Five components force six grids

We have proved the existence of a component which is a prism. Work in units of $1/6$. The prism vertices have weight one in the component. The matching edges have their three distinct tips outside, with $w$ equal to two. All other contacts are single, since all other common neighbors of pairs within the prism are already accounted for internally. Thus $w$ is one at sixty points, two at the three tips and zero on a set $Z$ of size 36.

If there are five components, each has size at most $36-3-4\cdot6=9$. All their weights are at most one since every vertex has more than three contacts outside its component and at most three of those contacts are tips. Any vertex of weight less than one has no single outside contact. By (O7) each of its neighbors in the component has degree at most three. It cannot be adjacent to a vertex of weight one, since that vertex would need at least four neighbors to reach neighbor sum three. So either the whole component has weight one or every vertex has degree at most three. In the latter case the component is cubic and (O7) is strictly positive throughout. Thus all five components are prisms. The matching tips are necessarily the same by (O4).

Index the three matching edges of each prism by their tips. Each of the sixty points of weight one sees one vertex in each prism, giving it five indices with repetition. For two fixed prisms, each pair of vertices across them with the same index has exactly one common neighbor of weight one, the other being their tip. So exactly $3\cdot2^2=12$ of the sixty points have equal indices in these two positions. Over the ten pairs of positions the total is 120. Five indices from three possibilities always give at least two equal pairs, with equality only at multiplicities $2,2,1$. Thus every point uses all three indices. Such a point cannot see a tip. It would give a second common neighbor to that tip and the prism vertex it sees at the corresponding index.

By (O4) each tip has total neighbor weight $12-4\cdot2=4$ and sees no point of weight one. Thus the tips form a triangle. For $z\in Z$ put $l_z$ equal to its number of neighbors among the tips. Its degree within $Z$ is $2+l_z$ by (O4). Each tip sees two other tips and ten vertices in the five prisms, leaving two contacts in the six remaining vertices of $Z$. These six include $T$ and have average induced degree $2+6/6=3$. Their maximum adjacency eigenvalue is at most three by anticompleteness to any of the prisms. Equality forces regularity, so the six form a prism as well. Each of the six vertices has one neighbor on the tip triangle. Within either triangle of this prism those neighbors are distinct. Its matching edges must have the tips as third vertices since the tips have already used all their neighbors and each edge from a tip to the prism needs a triangle. The six prisms now each give a grid with the tip triangle. This proves the theorem. $\square$

### At least three prisms with the same tips

In the same units of $1/6$, in any of the components a vertex with $l_i$ neighbors among the three tips has degree $d_i=2+l_i$ within the component. This follows by the same calculation at $z\in Z$, since all neighbors of a component outside itself have positive $w$. Thus $2\le d_i\le5$. Every coefficient $a_i$ in these units is at most one since each vertex has a neighbor of weight one outside. We will prove that every component of size at most eleven is a prism.

**A counting lemma for residues.** For a vector with entries in $\mathbb R/\mathbb Z$ assume that its neighbor sum at each zero is zero. Let $S$ be its support of size $f>0$, write $d_i'$ for the degree within $S$, and $k_j$ for the number of contacts at an outside point. No $k_j$ is one. Counting contacts, then pairs of contacts as in (O6), gives
```math
 \sum_{j\notin S} k_j=14f-\sum d_i',\qquad
 \sum_{j\notin S} k_j(k_j-2)=2f(f-8)-\sum d_i'(d_i'-1).
```
In particular $f\ge8$. If the doubled vector has the same zero-sum property and is nonzero, at most $f-8$ of the residues on $S$ can equal $1/2$. For $f\le11$ there are then at most $f^2/4$ unordered opposite pairs of residues on $S$, counting positions. Indeed for $h\le f-8$ halves the bound is $\binom h2+(f-h)^2/4$, by separating the other residues into two sides exchanged by negation.

Each outside point with two contacts uses an opposite pair, which has at most two common neighbors. Thus points with $k_j=2$ contribute at most $f^2$ to the first sum. For $k_j\ge3$ subtract $k_j(k_j-3)$ from $k_j(k_j-2)$ to recover $k_j$. With the two counts this gives
```math
 3f(10-f)+\sum_{i\in S}d_i'(d_i'-2)+
 \sum_{j:\,k_j\ge4} k_j(k_j-3)\ \le\ 0 . \tag{O10}
```
This inequality applies when the doubled vector is nonzero and $f\le11$.

Reduce the scaled $a_D$ modulo one. By (O4) its adjacency image is three times itself modulo one. Thus the counting lemma applies to the vector and its multiples. A zero reduction gives six ones and hence a prism. If the nonzero residues are all halves, there are $f/2$ units on them, and $6-f/2$ vertices of weight one. Thus for order at most eleven we have $f=8$ or $10$. In the first case each of the two vertices of weight one needs at least four contacts with the halves to reach neighbor sum three. This contradicts the second contact count at $f=8$. In the second case the single vertex of weight one would need six neighbors.

For a nonzero doubled vector, (O10) gives $f\ge10$ since each term $d_i'(d_i'-2)$ is at least $-1$. If $f=10$ and the whole component is fractional, all $d_i'\ge2$ and some are larger by the tip contacts, contradicting (O10). Otherwise there is one more point $y$ of weight one. It has degree at least four because all its neighbors have weight less than one. The total tip contact count on $S$ is strictly more than $6-l_y$ since each tip receives weight two and all contacts from $S$ have weight less than one. Thus
```math
 \sum d_i'=20+\sum_{i\in S} l_i-d_y >24-2l_y\ge18 .
```
The sum is even and therefore at least twenty. By Cauchy's inequality $\sum d_i'(d_i'-2)\ge0$. Now $k_y\ge4$ contradicts (O10).

Finally if $f=11$ then every point of the component is fractional. Each tip has at least three contacts. Their total is even by $d_i'=2+l_i$, hence at least ten, and some tip has at least four. Thus the last two sums in (O10) total at least $3\cdot10+4>33$, again impossible.

Consequently any component other than a prism has size at least twelve. There are at most $36-3=33$ available vertices and at least four components, so at most one can have this size or larger. At least three components are prisms, with the same three tips by the common vector $w$.

### A smaller set of scalar checks

Put $\epsilon_T=4$ in general, or take it to be $2$ if $T$ has no parallel partner in six grids, and zero if $O$ has no three pairwise anticomplete prisms with the same three tips. For every $d$-dimensional complex subspace $H\subset E^o$ with $d\ge3$, the symmetric far matrices with image in $H$ have dimension at most
```math
 \binom{d-2}{2}+\epsilon_T . \tag{O8}
```
Indeed, once the components are given, their normalized top eigenvectors are fixed. The matrices of rank at most three from the theorem therefore have the form $\sum_{D,D'} b_{DD'}a_D a_{D'}^t$. The coefficient matrix $b$ is symmetric, has zero diagonal and kills constants. For $l$ components this linear space has dimension $\binom l2-l$ by independence of the row sums. With four components it has dimension two. With five it has dimension five, but the rank-at-most-three part has dimension at most four. The rank equals the rank of $b$, and there is a rank-four example for $b$ given by putting $+1$ on a cycle of length five and $-1$ on the other off-diagonal entries. Indeed on the centered space this acts as twice the cycle adjacency plus the identity. An integral adjacency matrix cannot have the rational noninteger eigenvalue $-1/2$ by its monic characteristic polynomial.

There are only finitely many choices of components. Thus the affine intersection with the rank-at-most-three cone has dimension at most $\epsilon_T$, including the origin. As in [(O3)](fringe_equations.md#testing-the-equations-on-39-vertices), the cone has codimension $\binom{d-2}{2}$. The projective dimension theorem gives (O8).

Return to the first and last column requirements of (O2), putting $s=c-1$. Instead of all 153 scalar checks there, retain just the pairs meeting a chosen $a$-element subset of $D_E$, where $0\le a\le15$. Let $h_a$ be the resulting nullity. Then
```math
 \boxed{h_a-\left(28+\binom{16-a}{2}+\epsilon_T\right)\le m\le h_a .} \tag{O9}
```
Indeed $Y$ commutes with $A$ as before. Its negative block has zero diagonal since both $Y$ and $AY$ do. On a basis of evaluations in the remaining eight negative dimensions this leaves at most $\binom82=28$ parameters. On the kernel of this block the entire $Y$ is a far form on the positive eigenspace. The retained checks and the zero diagonal of $(A+4I)Y$ kill the chosen $a$ columns of that block, leaving an image in a space of dimension $18-a$. Now apply (O8). The argument uses the sign of the eigenvalue, with no definiteness assumption on the form.

For example, $a=4$ retains $17+16+15+14=62$ scalar checks and gives $h_4-98\le m\le h_4$. A nullity of 548, 549 or 550 would suffice for the target interval. This is a sufficient test whose nullity remains to be bounded.
