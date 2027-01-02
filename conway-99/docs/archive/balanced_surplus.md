# Balanced square surplus

29 December 2026. For every finite simple graph with Mathlib parameters $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, prove
```math
70\le \dim_{\mathbb Q}\mathrm{balancedSpace}(G).
```
Use the [original space](../../lean/Conway99/SquareBoundary.lean) with no symmetry hypothesis. This is a necessary condition under [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1). [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists existence as open. The [square correspondence bounds](square_correspondence.md) imply 41 and 953. A proof of 70 would make any bound of 69 from above sufficient for nonexistence.

[Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) determine the commuting matrices supported on the diagonal and edges. The dual space here uses nonedges and equal opposite diagonals. The [triangle rank identity](../../lean/Conway99/SquareSplit.lean) rules out a gain from dependent triangle equations. The approach here is to isolate the part of the dual space that does not come from the edge weights and study its contribution to the radical.
