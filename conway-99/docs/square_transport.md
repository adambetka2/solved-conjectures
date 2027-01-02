# Square transport

Research note, 28 December 2026. Unchecked candidate deductions for [Conway's question](../PROOF.md). No existence verdict, Lean verification or priority claim. The starting points are [42](../../conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md) for the right inverse question and [3.A](../../conjectures/solved/gromov-3a-controlled-curvature/PROOF.md) for transport of a sign. Neither manifold theorem applies directly.

## The operator

Let A be the adjacency matrix of a hypothetical srg(99,14,1,2). Then
```math
 A^2=12I-A+2J,\qquad \mathop{\mathrm{spec}} A=(14^1,3^{54},(-4)^{44}).
```
See [SrgSpectral.lean](../lean/Conway99/SrgSpectral.lean). Each edge lies in one triangle. Each vertex sees seven triangles, giving 231 triangles in all. Each edge ab lies in twelve squares. For each of the twelve neighbours d of a outside the triangle, b and d have exactly one common neighbour besides a. This construction bijects the twelve external neighbours at a and b. Every square is induced.

Make a multigraph T on triangles. Each square contributes two links, one per pair of opposite edges, between their containing triangles. Retain all multiplicities. T is loopless of degree 36 with 4158 links.

Give each triangle L a real weight z(L). Write B(z) for the symmetric zero-diagonal matrix with that weight on its three edges and zero on nonedges. Set
```math
 D z=[A,B(z)].
```
This is an adjoint equation. For a real skew matrix X, differentiate the triangle measurements of the orbit $e^{tX}Ae^{-tX}$, using measurement $\langle B(e_L),\cdot\rangle_F$. The derivative F satisfies
```math
 \langle z,F X\rangle=\mathop{\mathrm{tr}}([A,B(z)]X),\qquad F^*=-D.
```
These are ambient orbit variations. They need not preserve row sums or Boolean entries.

The commutator vanishes on the diagonal and on edges. For a square abcd with successive edge weights p,q,r,s, its ac and bd entries are $(r-p)+(q-s)$ and $(r-p)-(q-s)$. Each nonedge belongs to exactly one such square as a diagonal. Thus, with the combinatorial Laplacian counting multiplicities,
```math
 \boxed{\|Dz\|_F^2=4\sum_{LM\in E(T)}(z_L-z_M)^2,\qquad FF^*=4L_T.}
```

## Exact rank

If T has a component, put z equal to its indicator. Then B commutes with A, hence has constant row sum 2k since the 14-eigenspace is simple. On the 3-eigenspace the trace of B is
```math
 \mathop{\mathrm{tr}}((A+4I-18J/99)B)/7=(198k-36k)/7=162k/7.
```
This is an integer because the invariant eigenspace is rational and its integral lattice is preserved. Thus 7 divides k, so a nonempty component uses all seven triangles at every vertex. T is connected. The rank of F is 230. For a mean-zero requested change y the minimum norm solution is
```math
 X=-\tfrac14 [A,B(L_T^+y)].
```
The only scalar obstruction is the total sum. This alone cannot rule out a graph.

## A cut inequality

**Candidate.** Every nonempty proper subset of the 231 triangles has at least 28 links to its complement. A singleton has 36. The proof below borrows the moment argument in [adjacency rigidity](archive/adjacency_rigidity.md).

Take z to be its indicator, b the cut size, and c the number of selected triangles at each vertex. Since T has even degree, a counterexample has $b\le26$. Across an edge ij the bijection of external neighbours compares two lists containing $2(c_i-z_{L(ij)})$ and $2(c_j-z_{L(ij)})$ ones. Each mismatch is a cut link between the other two sides of the square. Summing counts each cut link twice. Hence
```math
 b\ge\sum_{ij\in E(G)}|c_i-c_j|.
```
The right hand side sums the boundaries of integer level sets. Any set with smaller side of size $3\le s\le49$ has boundary at least 36. For s equal to 3 use simplicity, and for larger s use $11s(99-s)/99$ from the spectral gap. Smaller sides of size one and two cost at least 14 and 26 respectively. Thus at most one nontrivial level occurs, with smaller side one or two. This contradicts $3\mid\sum_i c_i$ since 99 is divisible by three. Therefore c is constant.

Put $K=Dz$. It is a nonzero integral skew matrix supported on nonedges. Constant c gives
```math
 K\mathbf1=0,\qquad AK+KA=[A^2,B]=-K,\qquad \|K\|_F^2=4b\le104.
```
Let S be its nonzero rows, $m=|S|$. Every column w satisfies $(Aw)_x=0$ outside S. Each nonzero row has positive even squared norm because its sum vanishes. In particular $m\le52$.

### There is a row of squared norm two

Otherwise $m\le26$. For a row with entries in $`\{0,1,-1\}`$ with t of each sign, let p,n count neighbours in its positive and negative supports. Outside S they coincide. The expression $3p+3n-p^2-n^2-4pn$ is at most two everywhere and nonpositive outside S. Summing with the identity for $A^2$ gives
```math
 2m\ge60t-12t^2.
```
Indeed the omitted terms are the ordered internal edge counts of the two supports and four times the cross edge count. This excludes t equal to two or three.

For any row supported on s vertices, at least $14s-4\binom{s}{2}=s(16-2s)$ vertices see exactly one support vertex. This follows by subtracting twice the total pair overlaps from the incidence count. All such vertices lie in S. Squared norm four requires four unit entries, and squared norm six requires six unit entries or support three. All are excluded. Hence $m\le13$ by the norm budget. Now $2\le s\le7$ is excluded by the single-neighbour bound. Eight unit entries would give $m\ge24$ by the moment bound. For support eight with any larger entry, squared norm is at least 12 by parity. Support nine needs at least one entry of magnitude two by the zero sum. If all rows have support at least eight, every nonzero row therefore has squared norm at least ten, so $m\le10$. Each vertex of S then has at most one neighbour in S since K vanishes on edges and the diagonal. A positive support vertex has at least thirteen neighbours outside S, all of which must see a negative support vertex. Each negative vertex covers at most two of those neighbours. At least seven vertices of each sign would be required, impossible.

### Rows of squared norm two

Call their number l. Then $4m-2l\le104$. Each such row i has two targets p,q with opposite unit entries. All of $N(p)\mathbin{\triangle}N(q)$ lies in S, a set of size at least 24. If p,q are adjacent this difference has size 26 and contains both. Otherwise it has size 24 and misses both. In either case the union with p,q has size 26. Row i is outside that union because K is zero on edges. Hence $m\ge27$.

If every such row uses the same pair then $m\ge26+l$, incompatible with $l\ge2m-52$ and $m\ge27$. For two distinct pairs sharing one vertex, their neighbourhood differences each have size at least 24 and their symmetric difference also has size at least 24. Their union has size at least 36. For disjoint pairs, the differences intersect in at most eight vertices by four common-neighbour bounds. Thus $36\le m\le52$.

Let H consist of the h vertices in S with at least twelve neighbours in S. Every target lies in H, because only common neighbours of the pair can be outside S. If r of the l rows are outside H, the rows outside H contribute at least $2r+4(m-h-r)$, and the rows in H contribute at least $2r$ by skew symmetry. Thus the total is at least $4(m-h)$.

For $d=A\mathbf1_S$, put $\mu=14m/99$. Orthogonal projection off constants gives
```math
 h(12-\mu)^2\le\|d-\mu\mathbf1\|^2\le16m(1-m/99).
```
For $36\le m\le52$ the right side is at most 396 and $12-\mu\ge460/99$, so $h\le18$. For $m\ge45$ this gives $m-h\ge27$. For $40\le m\le44$ use $12-\mu\ge572/99$, giving $h\le11$. For $36\le m\le39$ use $12-\mu\ge642/99$, giving $h\le9$. In every range $4(m-h)\ge108$, which contradicts the norm budget. This finishes the proposed bound.

## Signed transport

Choose a cyclic orientation on each triangle. Give each directed edge ab the sign $\epsilon_{ab}$ of agreement with its cycle, and set $W_{ab}=\epsilon_{ab}z_{L(ab)}$ on edges, zero elsewhere. W is skew. Opposite sides ab and dc of abcd are compared in parallel order. Put $\sigma_{LM}=\epsilon_{ab}\epsilon_{dc}$ on that link. For the signed equation the cancellation is global. With successive directed entries $p,q,r,s$ on abcd, the two diagonal entries of the commutator are $q+s-p-r$ and its negative. The square contributes $4((p+r)-(q+s))^2$ to the squared norm. The sum of $(p+r)(q+s)$ over all squares vanishes. Group consecutive products by their intervening vertex. Each unordered pair of neighbours from distinct incident triangles gives exactly one square there, and the two outgoing values from each incident triangle sum to zero. This is the cancellation used by [Davis and Codex, section 3](https://itsdavis.com/solved-conjectures/results/conway-99-transport/directed/). Hence
```math
 \|[A,W]\|_F^2=4\sum_{LM\in E(T)}(z_L-\sigma_{LM}z_M)^2.
```
The edge and diagonal entries vanish by cyclic orientation. Changing a triangle orientation switches all its incident signs. Connectivity implies a one-dimensional kernel if all loop products are positive and zero kernel if one is negative. Unlike the glide in 3.A, a negative loop is not yet a contradiction. A proof using that mechanism needs an independent reason forcing a nonzero parallel orientation as well as a forced negative loop.

## Nonexistence strategy

Assume a graph with the stated parameters exists. Seek a contradiction valid without any symmetry assumption. The cut inequality gives $e\le18t-14$ for the number of internal links among any proper nonempty set of t triangles. It controls unsigned transport. It does not force a nonzero signed kernel.

[Signed transport](archive/signed_transport.md) establishes the negative-loop side, even after allowing a localized set of exceptions. The commuting-matrix obstruction without exceptions also follows from [Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/conway-99-transport/directed/). The missing step is to force an orientation whose exceptional set is small enough to contradict the bound. Local inversion does not supply such an orientation. Follow rule 4.8 throughout.
