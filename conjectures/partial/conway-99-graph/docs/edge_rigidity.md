# Edge rigidity

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) as [locked](../lean/Conway99/MathlibStatement.lean), with [the case marked open](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html). Aim to recover a [primitive matrix](square_correspondence.md) $Y$ from the negative projection $P_FY(e_x-e_y)$ on a single edge $xy$. The graph may have trivial automorphism group. A full recovery argument would give $m\le273$, which would contradict $m\ge288$. The problem is whether vanishing on one oriented edge propagates to all edges of the graph.

The [least eigenvalue framework criterion](https://arxiv.org/pdf/1512.04972#page=11) motivated checking which measurements are available. For a symmetric form on a space of dimension 44 the vertex and edge measurements alone would give at most 792 scalar constraints on 990 variables. Here the block goes between two eigenspaces and the additional constraints use the 12 parallel opposites of each edge. The proposed argument combines the pairing between opposite directions with the two eigenvalue equations on the graph of oriented edges. No rigidity theorem for generic positions is assumed.
