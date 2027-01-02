# Edge rigidity

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) as [locked](../../lean/Conway99/MathlibStatement.lean), with [the case marked open](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html). Aim to recover a [primitive matrix](square_correspondence.md) $Y$ from the negative projection $P_FY(e_x-e_y)$ on a single edge $xy$. The graph may have trivial automorphism group. A full recovery argument would give $m\le273$, which would contradict $m\ge288$. The problem is whether vanishing on one oriented edge propagates to all edges of the graph.

The [least eigenvalue framework criterion](https://arxiv.org/pdf/1512.04972#page=11) motivated checking which measurements are available. For a symmetric form on a space of dimension 44 the vertex and edge measurements alone would give at most 792 scalar constraints on 990 variables. Here the block goes between two eigenspaces and the additional constraints use the 12 parallel opposites of each edge. The proposed argument combines the pairing between opposite directions with the two eigenvalue equations on the graph of oriented edges. No rigidity theorem for generic positions is assumed.

## Edge measurements

All statements are in `Conway99.Correspondence`. Write $d_{xy}=e_x-e_y$ and $U_{xy}=P_F Yd_{xy}$. For a primitive matrix $Y$ the block $P_FY$ and its transpose sum to $Y$. By [direction_triangle](../../lean/Conway99/EdgeDirection.lean), on an ordered triangle $x,y,z$ the three values $U_{xy}(x),U_{xy}(y),U_{xy}(z)$ coincide. This uses the curl equation. The two restrictions are independent on $F$, as seen by testing the projected coordinate vectors at $x$ and $z$. Hence [direction_rank](../../lean/Conway99/EdgeDirection.lean) gives rank at most 42.

For an oriented square $x,y,v,u$, [direction_swap](../../lean/Conway99/EdgeDirection.lean) gives
```math
 d_{uv}^t U_{xy}=-d_{xy}^t U_{uv}.
```
Indeed $d_{uv}^tYd_{xy}=0$ by the opposite signs on the two diagonals. Also [parallel_modes](../../lean/Conway99/ParallelModes.lean) gives
```math
 \sum_{uv\parallel xy} P_FYd_{uv}=4P_FYd_{xy},\qquad
 \sum_{uv\parallel xy} P_EYd_{uv}=-3P_EYd_{xy}.
```
Both statements apply to every square-space matrix. Each sum uses [the twelve other directed edges](../../lean/Conway99/DartSquares.lean) so oriented. The sum of their differences is $(A+I)d_{xy}$ and $Y(A+I)=-AY$.

## Forced vanishing and the open implication

Fix any triangle ordering $c$ and any face $T$. Write $x=c.x(T), y=c.y(T), z=c.z(T)$. Let $R$ be the subspace of primitive matrices with $U_{xy}=0$. By [edge_rest_bounds](../../lean/Conway99/EdgeDirection.lean),
```math
 15\le\dim R,\qquad m\le273+\dim R.
```
Since $U_{xy}=0$, the column difference $Yd_{xy}$ lies in $E$. Each of the twelve opposite edges has $d_{xy}^t U_{uv}=0$. This gives one scalar equation per edge. It does not imply $U_{uv}=0$.

The twelve values $Y_{yu}$ for $`u\in N(x)\setminus\{y,z\}`$ sum to $(YA)_{yx}=0$ on $R$. Imposing their individual vanishing gives a subspace $S$ satisfying
```math
 4\le\dim S,\qquad m\le284+\dim S
```
by [edge_values_rank and silence_bounds](../../lean/Conway99/EdgeSilence.lean). By [silence_support](../../lean/Conway99/EdgeSilence.lean), for $Y\in S$ both columns vanish on $N(x)\cup N(y)$. The difference is a $3$-eigenvector supported on the 72 other vertices, possibly zero. Neither column is asserted nonzero.

The [edge_recovery_test](../../lean/Conway99/EdgeDirection.lean) is conditional on finding, in each graph, some ordering and face with $R=0$. Even a bound $\dim R\le7$ would give $m\le280$. For $S$ the test would need $\dim S\le3$ or better. The remaining obstruction is to control the rest of the matrix, including when both endpoint columns vanish entirely.

## Checks

Run `lake build +Conway99.ParallelModes`. The ten declarations above, including `rest_column`, use only `propext`, `Classical.choice` and `Quot.sound`. A fresh reader checked the statements against the source without reading the proofs. The joint export passed `leanchecker-paranoid --from-export`.
