# Balanced square periods

## Statement on 29 December 2026

For every finite type and every simple graph satisfying Mathlib's
$G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, the [target](../../lean/Conway99/BalancedTarget.lean)
is $100\leq \dim_{\mathbb Q}\mathrm{balancedSpace}(G)$.
The [earlier target](../../lean/Conway99/BalancedPeriods.lean) asks for 89.
The [space](../../lean/Conway99/SquareBoundary.lean) uses opposite signs on
the diagonals of each square, zero edge sums and equal opposite entries
after applying $L(X)=AX+XA+X$. There is no restriction on automorphisms.
The two thresholds would make 99 and 88 respectively sufficient as upper bounds for nonexistence in
[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1).
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists the existence question as open.

The [existing lower bound](../../lean/Conway99/BalancedSurplus.lean) counts
solutions coming from symmetric edge weights. The [Davis and Codex
commutant result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md)
studies support on edges and the diagonal. Here the dual matrices are
supported on nonedges. Separate the images of edge weights and the
constant matrix on nonedges, then count the remaining commuting matrices
and their contribution to the radical of the shifted trace pairing.
