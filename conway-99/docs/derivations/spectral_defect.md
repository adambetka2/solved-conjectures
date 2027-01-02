# Spectral obstructions

[Statement and scope](../../PROOF.md) · The estimates below describe individual methods. See the [current bounds](../../PROOF.md#current-bounds) for the combined result.

### 1. Period-space obstruction to unconditional $350\le m$

By [`period_rank`](../../lean/Conway99/BalancedPeriods.lean) and [`spectral_equivalents`](../../lean/Conway99/SpectralRelations.lean),

$$
m+k=298+p,\qquad 350\le m\iff 52+k\le p\iff \dim_{\mathbb Q}\mathrm{modeImage}(G)\le1729.
$$

Equivalently, in `three_fifty_of_spectral_floor` the average eigenvalue of $\mathrm{spectralDefect}(G)$ on `modeImage G` is $\frac{6645/7}{2079-m}=\frac{6645/7}{1781+k-p}$, which exceeds $1329/2422=(6645/7)/1730$ if and only if $52+k\le p$. No operator test of the form `square_lower_test` can certify $350\le m$ on a graph with $p\le51+k$:

* In $K_3\square K_3$ with parameters $(9,4,1,2)$, [`RookPeriods`](../../lean/Conway99/RookPeriods.lean) proves $p=0$.
* Across the eight known $(243,22,1,2)$ graphs built by [sister_graphs.py](../../experiments/sister_graphs.py) from [Djematene's Zenodo 25077279 formulas](https://zenodo.org/records/25077279) ([observation_budget.md](../archive/observation_budget.md)), $k=0$ and $p\le|\mathrm{grids}|$ hold in all eight, with $G_7$ having $p=94$ out of $\dim D=13365$ ($p/\dim D\approx0.00703$, compared with $52/2079\approx0.02501$ required for $350\le m$ at $99$ vertices).
* Under the unproved asymmetric target `PeriodsFromGrids` ($p\le|\mathrm{grids}(G)|$), [`joint_targets_grids`](../../lean/Conway99/SpectralRelations.lean) shows that $350\le m$ forces $|\mathrm{grids}(G)|\ge52$. Any asymmetric graph with at most $51$ grids (including any prism-free or grid-free candidate, where $p\le|\mathrm{grids}(G)|$ gives $p=0$ and $m=298-k\le298$) therefore violates $350\le m$.

### 2. Local Möbius-ladder obstruction in the fourth moment

A positive summand $`\mathrm{twoSteps}_{a,b}\,\mathrm{twoSteps}_{a,b^{\mathrm{symm}}}`$ in `mobiusMass G` requires non-returning $2$-step parallel walks $a\to d_1\to b$ and $a\to d_2\to b^{\mathrm{symm}}$. When the eight endpoint vertices of $a,b,d_1,d_2$ are distinct, the four squares form an $8$-vertex $3$-regular Möbius $4$-ladder (Wagner graph $M_8$), which contains four squares rather than the six squares of an untwisted $3$-cube $Q_3$.

Around one dart, arranging ten $3$-cubes and twenty Wagner graphs along a $10$-cycle on the external neighbors satisfies degree $14$, one common neighbor on edges and at most two common neighbors on nonedges, so local two-step incidence rules alone do not force $\mathrm{mobiusMass}(G)\le161\cdot1386$.
