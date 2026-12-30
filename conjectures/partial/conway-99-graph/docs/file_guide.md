# Conway 99 file guide

Start with the [current results](../PROOF.md). Choose a row and open only the material relevant to the missing implication. A note can contain both checked reductions and conjectures.

| Question | Working notes | Lean entry points |
|---|---|---|
| Where can independent periods come from? | [Few grids](few_grids.md), [triangle stars](line_stars.md) | [GridPeriods](../lean/Conway99/GridPeriods.lean), [LineStarBounds](../lean/Conway99/LineStarBounds.lean) |
| What survives the binary equations? | [Boundary turns](boundary_turns.md), [diagonal lifts](diagonal_lifts.md) | [Perimeters](../lean/Conway99/BoundaryTurnPerimeters.lean), [exterior test](../lean/Conway99/BoundaryTurnExterior.lean), [lift targets](../lean/Conway99/DiagonalLiftTargets.lean) |
| Can a single eigenspace bound the remainder? | [Block tests](block_tests.md) | [BinaryRemainder](../lean/Conway99/BinaryRemainder.lean) |
| Can local measurements determine a matrix? | [Pair cuts](pair_cuts.md), [neighbor modes](neighbor_modes.md), [39 vertices](outer_test.md) | [PairCutRank](../lean/Conway99/PairCutRank.lean), [NeighborModeTests](../lean/Conway99/NeighborModeTests.lean), [OuterGram](../lean/Conway99/OuterGram.lean) |
| Can changing the third vertex force a contradiction? | [Three columns](triple_columns.md), [support](triple_support.md), [correction defects](triple_defects.md) | [Triangle rotations](../lean/Conway99/SquareSplit.lean) |
| Which paper calculations are available? | [Square interval index](square_interval.md) | Check coverage in [PROOF.md](../PROOF.md#paper-arguments). |
| Why did the old inequalities stop? | [Rank barrier](rank_barrier.md), [observation budget](archive/observation_budget.md) | [KernelBarrier](../lean/Conway99/KernelBarrier.lean), [RankBarrier](../lean/Conway99/RankBarrier.lean) |
| Where are the earlier transport arguments? | [Square transport](square_transport.md), [transfer dimension](transfer_dimension.md), [triangle lifts](triangle_lifts.md) | [Earlier module table](archive/earlier_results.md#lean) |

## Targeted lookup

From this directory, search the [Lean modules](../lean/Conway99/) for a declaration. Include the [archive](archive/index.md) and [paper derivations](derivations/) explicitly for prior-work searches. The local .ignore affects ripgrep discovery only. Git still tracks the files.

```sh
rg -n 'theorem (period_rank|boundaryTurn_quotient_targets)' lean/Conway99
rg --no-ignore -n 'period_rank' docs/archive docs/derivations
```

[Verification commands](../PROOF.md#verification) run from the repository root. Consult the [source comparison](literature_status.md) before new work. Historical search programs in the [experiment directory](../experiments/) are retained for provenance. Follow the [structural proof rules](../AGENTS.md).
