# Extending the square operator to edges

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/TransportEnergy.lean) unchanged. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists this case as open. For every finite graph with Mathlib parameters $99,14,1,2$ seek the upper bound $m\le333$ for the [rational square space](square_correspondence.md). A lower bound of 334 would then rule out the graph.

The intermediate target here is $m\le784$, compared with [the estimate of 865](joint_trace.md). Use the 364 dimensions of symmetric edge weights with zero row sums and triangle sums. Extend the operator on square weights by a block on these edge weights. The [section of the commutator](../../lean/Conway99/EdgeSection.lean) should keep the rank unchanged. The aim is to increase the trace relative to the second moment in the rank bound.

Use the [matrix identities for ordered edges](../../lean/Conway99/EdgeStars.lean) to compute the first two moments of the edge block. For the other two blocks, take a signed impulse on a square, move both endpoints and project the edge entries away from vertex contributions.

## Remaining implication

This route was set aside before proving the intermediate estimate. It does not explain how to force $2079-m\ge1746$. For the operator $K=3(Z+12P)+T+121D$, a possible enlarged matrix has blocks $K$, $cW$, $cW^*$ and $c^2(11I+H)/3$. Here $H$ is the compression of the opposite-edge operator to the 364-dimensional subspace and $W(B)=P(ABA)$ on that subspace. The proposed rank comparison uses $L(B)=-L(\partial W_B)$ for the skew section $W_B$ of $B$. Even with the expected second moments, a trace argument on these blocks alone would leave a large gap to 333. No new dimension bound is asserted here.
