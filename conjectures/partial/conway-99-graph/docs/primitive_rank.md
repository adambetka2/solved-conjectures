# Rank of a primitive weight

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/TransportEnergy.lean) unchanged. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. For every finite graph with Mathlib parameters $99,14,1,2$ seek a contradiction between the [forced square dimension](edge_gap.md) and an independent restriction on the [primitive weights](square_correspondence.md).

Write $E,F$ for the rational adjacency eigenspaces of eigenvalues $3,-4$, of dimensions $54,44$. Fix arbitrary bases $e_j,f_i$. For a primitive matrix $Y$ let $B(Y)_{ij}=f_i^t Y e_j$. Take the complex span of these matrices, allowing arbitrary complex linear combinations. The proposed sufficient upper bound is that **each nonzero member of this span has rank at least 42**. This condition would give $m\le270$.

The method uses the dimension argument of [Cubitt, Montanaro and Winter, Proposition 6](https://arxiv.org/pdf/0706.0705#page=2). A space of $44$ by $54$ matrices over the complex numbers with all nonzero ranks greater than $r$ has dimension at most $(44-r)(54-r)$. The bound for $r=41$ is $39$. For $r=40$ it is $56$. Under existence, $m\ge288$ and the primitive dimension is $m-231\ge57$. Therefore the first task is to deduce the existence of a nonzero matrix of rank at most 40. The next is to use the graph equations to rule out those ranks. The dimension argument alone cannot give this exclusion. The graph need not have any nonidentity automorphism.
