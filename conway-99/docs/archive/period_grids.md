# Periods and grids

## Target, locked 29 December 2026

For every graph satisfying Mathlib's `G.IsSRGWith 99 14 1 2` whose only automorphism is the identity, prove $p\le g$. Here $p=\dim\mathrm{periodSpace}(G)$ and $g$ is the number of induced $K_3\square K_3$. The Lean statement is `PeriodsFromGrids` in [PeriodGrids](../../lean/Conway99/PeriodGrids.lean). **It is a definition of the target and has not been proved.**

The theorem [`grid_period`](../../lean/Conway99/GridPeriods.lean) gives $g\le p+1$. The target therefore says $`p\in\{g-1,g\}`$. Without grids it says $p=0$.

## Proved in Lean

Write $C$ for `squareDual`, the symmetric matrices supported on nonadjacent pairs, equal on the two diagonals of every square and commuting with $A$. Let $L(X)=AX+XA+X$. A thin edge weight $B$ has $L(B)\in C$. It has zero diagonal, zero row sums and zero sum on every triangle. The space `edgeShifts` is $L$ of the thin edge weights. The decomposition behind [`period_rank`](../../lean/Conway99/BalancedPeriods.lean) gives $\dim C=p+1+\dim\mathrm{edgeShifts}$, with the extra dimension from $J-I-A$.

For a grid $S$ call $\sum_{i,j\in S}X_{ij}$ its grid sum.

| Statement | Content |
| --- | --- |
| `grid_sum_shift` | Every grid sum of an element of `edgeShifts` is zero. |
| `detected_periods` | If the elements of $C$ with all grid sums zero lie in `edgeShifts`, then $g=p+1$. |
| `detected_grid` | Under the same hypothesis a grid exists. |
| `free_not_detected` | If there is no grid, some element of $C$ is outside `edgeShifts`. |

The hypothesis is the definition `GridsDetect`. It has not been proved for any graph with these parameters.

For the first statement, the shift is self-adjoint and $L(J_S)=7J_S+\psi\mathbf1^t+\mathbf1\psi^t$ for the indicator $\psi$ of $S$. Since $B\mathbf1=0$ the grid sum of $L(B)$ is seven times that of $B$. The latter vanishes because the edges inside $S$ form six triangles.

## Evidence from the two existing graphs

These are floating-point ranks outside Lean, computed by characters on $\mathbb F_3^2$ and $\mathbb F_3^5$.

| Graph | $\dim C$ | grids | $p$ | rank of grid sums on $C$ | elements of $C$ with zero grid sums |
| --- | --- | --- | --- | --- | --- |
| $K_3\square K_3$ | 1 | 1 | 0 | 1 | only zero |
| Berlekamp, van Lint and Seidel | 3025 | 1485 | 1484 | 1485 | exactly `edgeShifts`, dimension 1540 |

So the analogue of `GridsDetect` holds in both. [The earlier note](grid_tests.md#two-existing-graphs) recorded only the agreement of counts. Both graphs are highly symmetric and rich in grids. They say nothing about a graph without grids.

**Consequence for the target.** A graph without grids can satisfy the target but cannot satisfy the law seen in the two existing graphs, because $J-I-A$ is never an edge shift. A proof that the law holds for all graphs in the family would force a grid to exist. This is a different and stronger statement than the target.

## Approaches

An approach is called dead only with a counterexample to its key lemma. Otherwise it is open or parked.

| Approach | State | Missing lemma | What would kill it |
| --- | --- | --- | --- |
| Integration of $X$ from edge weights | Open | An element of $C$ with zero grid sums lies in `edgeShifts` $`+\,\mathbb Q(J-I-A)`$. This version makes sense without grids, where it is equivalent to $p=0$. | An element of $C$ in one of the two graphs violating it. Tested numerically, none exists. |
| Forms on the $-4$ eigenspace | Open | Without grids, a trace-free form equal on all squares is zero, so $n=0$ in `matching_periods`. | A structural source of such forms other than grids. |
| $n=0$ from the local rules alone | **Dead** | The same without excluding grids. | The graph on 243 vertices has a 121-dimensional space of such forms, 120 of them trace-free. |
| Entrywise products, giving 0/1 matrices | **Dead** | $C$ is closed under entrywise products. | In the graph on 243 vertices a random element of $C$ commutes with $A$ but its entrywise square does not. |
| Edge values of $AX$ | Parked | A bound on $`K=\{X\in C: AX=0\text{ on edges}\}`$. On paper a period has $(AX)_{ij}=\alpha_i+\alpha_j+\beta_T$ on edges with zero row sums, a space of dimension 230, so $p\le230+\dim K$. This is not in Lean. | In the graph on 243 vertices $\dim K=704$, so $K$ is not zero from local rules. |
| Amply regular graphs without grids as a test bed | Parked | A replacement for $C$ outside strongly regular graphs. | The shift of a thin weight need not commute with $A$ when $A^2$ is not a combination of $I,A,J$. |
| Integrality at 7 | Parked | Produce an integral thin $B$ with every square sum congruent to 1 modulo 7. | Any grid kills it. See below. |

**What the failures share.** Each failed step used only one triangle per edge and two common neighbors per nonedge. The graph on 243 vertices satisfies those rules, so such steps cannot see the difference between having grids and not having them. In that graph every pair of triangles at a vertex spans a grid. The missing input is a use of the absence of grids. No graph without grids is available to test on.

### Integrality

This is a paper calculation, not in Lean. Suppose an integral thin $B$ has $L(B)\equiv t(J-I-A)$ modulo $n$. The rows of $L(B)$ have sum zero, so $n\mid84t$. The total over all 2079 squares is also zero, so $n\mid2079t$. For $t=1$ this leaves $n\mid21$, which excludes 11. If a grid exists, its nine squares give $n\mid9$. Thus a solution with $t=1$ and $n=7$ would certify that there are no grids. No construction of $B$ was found, and none can come from rules that also hold when grids exist. This gives a certificate for the absence of grids and no information about $p$.

## Prior work

One general search on 29 December found no paper on matrices commuting with a strongly regular graph and equal on the diagonals of its squares. The registries in the project rules were not searched for this statement. Priority is unchecked.

## Verification

Run `lake build +Conway99.PeriodGrids`. The axiom lists of the four theorems contain only `propext`, `Classical.choice` and `Quot.sound`. Their joint export passed `leanchecker-paranoid --from-export`. A blind statement review found no mismatch. It noted that `Diagonal.grids` is defined as the nine-vertex sets inducing a 4-regular graph, identified with rook graphs by [`grid_iff`](../../lean/Conway99/GridRecognition.lean), and that `GridsDetect` is false without grids, so it cannot settle the case $g=0$ of the target.
