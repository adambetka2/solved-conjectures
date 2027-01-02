# Paired neighbors

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. Work over the rationals. A reduction in the dimension $k$ of the edge kernel helps the lower bound through $m=298+p-k$. Seek $301\le m\le400$ on [square weights](square_correspondence.md).

[`signed_degrees`](../../lean/Conway99/SignedDegrees.lean) leaves 0, 2 and 4 for the common number of positive entries per row of an edge-kernel weight with entries $0,1,-1$. Test the unconditional exclusion of 2. No cut or automorphism hypothesis is allowed. [`signed_neighbors`](../../lean/Conway99/EdgeProducts.lean) identifies positive and negative common neighbor counts. The proposed argument pairs the two negative neighbors with a positive row and tests the resulting equation against a symmetric partial inverse of the positive graph. The vertex count 99 is odd, so a degree-two graph must have an odd cycle. No candidate graph or list of local configurations is needed.

## Verified result

[`signed_not_two`](../../lean/Conway99/TwinWeights.lean) rules out the common count two. [`signed_zero_four`](../../lean/Conway99/TwinWeights.lean) says that if every entry of $X\in\mathrm{edgeKernel}(G)$ is $0,1,-1$ and every row has exactly $r$ entries equal to one, then $r=0$ or $r=4$. These statements require only Mathlib's graph parameters in addition to the stated weight hypotheses. Entries off the edges are zero. The row sums are zero, so the negative counts agree with the positive ones.

This leaves common count four, nonconstant counts and rational weights with other entries. It does not improve the general bound $k\le9$ or $m\ge289$ by itself.

### The two positive neighbors

Write $P,N$ for the adjacency matrices of the positive and negative edges. If $r=2$, each has two neighbors per row. The count $P^2=N^2$ follows from [`signed_pair`](../../lean/Conway99/EdgeProducts.lean). Fix $x$ and take its two negative neighbors $a,b$. They have a common negative neighbor $x$, so they also have a common positive neighbor $z$. Then $z\ne x$ and $N(x)=P(z)$ as neighbor sets. Also $x$ and $z$ are nonadjacent since they have two distinct common neighbors $a,b$. This is [`twin_row`](../../lean/Conway99/TwinNeighbors.lean). We only need a partner separately for each $x$.

### A partial inverse

In an arbitrary finite simple graph of odd order and constant degree two, with adjacency $P$, there is a symmetric rational $Y$ with
```math
 PY=\mathop{\mathrm{diag}}(t),\qquad \sum_i t_i>0 .
```
One way to see the assertion is to invert on any odd cycle and use zero on its complement. For the Lean proof, [`twin_perms`](../../lean/Conway99/TwinCycles.lean) uses Hall's theorem to express the two neighbors at $i$ as $f(i)$ and $g(i)$ for permutations $f,g$. These permutations carry nullvectors of $P$ to nullvectors by composition. Indeed the neighbors of $i$ are also $f^{-1}(i)$ and $g^{-1}(i)$, so for $Pv=0$ one has
```math
 (P(v\circ f))_i=v_i+v_{f(g^{-1}(i))}=0.
```
This makes the set $U$ where every nullvector vanishes closed under adjacency, by `twin_stable`.

If $U$ were empty, choose for each vertex a nullvector nonzero there. Put their values at $x$ into one vector $z_x$. Thus $z_x\ne0$ and $z_{f(x)}=-z_{g(x)}$ for every $x$. Mark exactly one of each opposite pair of nonzero vectors using a fixed order. The total number of marks on the two lists $f(x),g(x)$ equals the order of the graph, and is also twice the number of marked vertices. This proves [`twin_odd`](../../lean/Conway99/TwinSupport.lean).

Take $D$ to be the diagonal indicator of $U$. Then $D^2=D$, $PD=DP$ and $\ker P\subseteq\ker D$. The [symmetric inverse lemma](../../lean/Conway99/TwinTrace.lean) gives $Y$. In detail, write $D=CP$, so $PC^\top=D$. Now $Y=CD=CPC^\top$ is symmetric, and $YP=CPD=D$. This proves [`twin_block`](../../lean/Conway99/TwinSupport.lean). The existence of $C$ only uses linear algebra over the rationals.

### Contradiction

For every $x$ choose the partner $z$ above. By [`twin_product`](../../lean/Conway99/TwinNeighbors.lean) the row at $x$ of $XY=(P-N)Y$ is
```math
 t_x e_x^\top-t_z e_z^\top .
```
Thus $\mathop{\mathrm{tr}}(XY)>0$ but $\mathop{\mathrm{tr}}(XYA)=0$. Symmetry of $A,X,Y$ gives
```math
 0=\mathop{\mathrm{tr}}((AX+XA+X)Y)
  =2\mathop{\mathrm{tr}}(XYA)+\mathop{\mathrm{tr}}(XY).
```
This is the contradiction in [`twin_obstruction`](../../lean/Conway99/TwinTrace.lean). It does not need $Y$ to be positive semidefinite.

### Verification

`lake build +Conway99.TwinWeights` compiled all five modules. Axiom checks on the 18 declarations used only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` was accepted by `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the statements back to mathematics and checked the definitions and quantifiers.
