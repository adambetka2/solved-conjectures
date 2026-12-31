# Research archive

[Current bounds and priorities](../../PROOF.md) · [Earlier statements and proofs](earlier_results.md) · [Source record](source_record.md)

This is the subject catalogue at the 30 December checkpoint. Historical bounds and work plans are dated. Some notes mix formal proofs with unverified arguments. Follow an individual link for provenance or a specific missing step.

## Topics

[Problem and sources](#problem-and-sources) · [Square space and bounds](#square-space-and-bounds) · [Periods and grids](#periods-and-grids) · [Binary equations and surfaces](#binary-equations-and-surfaces) · [Columns and local recovery](#columns-and-local-recovery) · [Ranks, products and support](#ranks-products-and-support) · [Incidence, transport and labels](#incidence-transport-and-labels) · [Method limits and earlier estimates](#method-limits-and-earlier-estimates) · [Fixed comparison graphs](#fixed-comparison-graphs) · [Historical computations](#historical-computations)

Programs are indexed for provenance. Use only structural arguments for Conway 99. Do not run searches, exhaustive case generators or solvers. Fixed examples can help check a proposed identity. See the [limits](../../PROOF.md#limits-of-the-methods) before revisiting older estimates.

## Problem and sources

**Lean**  [Statement](../../lean/Conway99/Statement.lean) · [MathlibStatement](../../lean/Conway99/MathlibStatement.lean)

**Notes**

- [Adjacency rigidity](adjacency_rigidity.md)
- [Literature status](../literature_status.md)
- [Structural notes](structural_notes.md)

## Square space and bounds

**Lean**  [ShiftTrace](../../lean/Conway99/ShiftTrace.lean) · [SquareSplit](../../lean/Conway99/SquareSplit.lean) · [BalancedPeriods](../../lean/Conway99/BalancedPeriods.lean) · [EdgeNine](../../lean/Conway99/EdgeNine.lean) · [RunTotal](../../lean/Conway99/RunTotal.lean)

**Notes**

- [Balanced dimension](balanced_dimension.md)
- [Balanced periods](balanced_periods.md)
- [Balanced surplus](balanced_surplus.md)
- [Primitive rank](primitive_rank.md)
- [Square correspondence](square_correspondence.md)
- [Square defects](square_defects.md)
- [Square interval](../square_interval.md)
- [Square inverse](square_inverse.md)
- [Square value](square_value.md)

## Periods and grids

**Lean**  [GridPeriods](../../lean/Conway99/GridPeriods.lean) · [GridResidue](../../lean/Conway99/GridResidue.lean) · [GridTargets](../../lean/Conway99/GridTargets.lean) · [QuietPeriods](../../lean/Conway99/QuietPeriods.lean) · [DualColumns](../../lean/Conway99/DualColumns.lean) · [LineStarBounds](../../lean/Conway99/LineStarBounds.lean) · [LineStarVisibility](../../lean/Conway99/LineStarVisibility.lean)

**Notes**

- [Dual ceiling](dual_ceiling.md)
- [Few grids](../few_grids.md)
- [Grid tests](grid_tests.md)
- [Grid trade](grid_trade.md)
- [Line stars](../line_stars.md)
- [Missed periods](missed_periods.md)
- [Nonedge splits](nonedge_splits.md)
- [Outer loads](outer_loads.md)
- [Period carriers](period_carriers.md)
- [Period grids](period_grids.md)
- [Period pencil](period_pencil.md)
- [Period sources](period_sources.md)
- [Period split](period_split.md)
- [Rational surfaces](rational_surfaces.md)
- [Rotation periods](rotation_periods.md)
- [Surface cohomology](surface_cohomology.md)
- [Surface moves](surface_moves.md)

**Programs**

- [`line_stars.py`](../../experiments/line_stars.py)
- [`period_pencil.py`](../../experiments/period_pencil.py)
- [`rational_surfaces.py`](../../experiments/rational_surfaces.py)
- [`tight_sets.py`](../../experiments/tight_sets.py)

## Binary equations and surfaces

**Lean**  [BoundaryTurnBalance](../../lean/Conway99/BoundaryTurnBalance.lean) · [BoundaryTurnClasses](../../lean/Conway99/BoundaryTurnClasses.lean) · [BoundaryTurnSamples](../../lean/Conway99/BoundaryTurnSamples.lean) · [BoundaryTurnPerimeters](../../lean/Conway99/BoundaryTurnPerimeters.lean) · [BoundaryTurnExterior](../../lean/Conway99/BoundaryTurnExterior.lean)

**Notes**

- [Binary bases](binary_bases.md)
- [Binary incidence](binary_incidence.md)
- [Boolean certificates](boolean_certificates.md)
- [Boundary turns](../boundary_turns.md)
- [Outer surfaces](outer_surfaces.md)
- [Parity defect](parity_defect.md)
- [Square parity](square_parity.md)
- [Square residues](square_residues.md)

**Programs**

- [`boundary_turns.py`](../../experiments/boundary_turns.py)
- [`square_lifts.py`](../../experiments/square_lifts.py)
- [`square_residues.py`](../../experiments/square_residues.py)
- [`square_surfaces.py`](../../experiments/square_surfaces.py)

## Columns and local recovery

**Lean**  [PairCutRank](../../lean/Conway99/PairCutRank.lean) · [PairCutTips](../../lean/Conway99/PairCutTips.lean) · [NeighborModeTests](../../lean/Conway99/NeighborModeTests.lean) · [OuterGram](../../lean/Conway99/OuterGram.lean)

**Notes**

- [Axis counts](axis_counts.md)
- [Block tests](../block_tests.md)
- [Column cycles](column_cycles.md)
- [Column extension](column_extension.md)
- [Column recovery](column_recovery.md)
- [Edge extension](edge_extension.md)
- [Edge readings](edge_readings.md)
- [Edge rigidity](edge_rigidity.md)
- [Edge windows](edge_windows.md)
- [Independent triples](independent_triples.md)
- [Kernel split](kernel_split.md)
- [Neighbor modes](../neighbor_modes.md)
- [Observation budget](observation_budget.md)
- [Outer modes](outer_modes.md)
- [Pair cuts](../pair_cuts.md)
- [Pair rigidity](pair_rigidity.md)
- [Paired neighbors](paired_neighbors.md)
- [Triangle columns](triangle_columns.md)
- [Triple columns](../triple_columns.md)
- [Triple defects](../triple_defects.md)
- [Triple support](../triple_support.md)

**Programs**

- [`axis_costs.py`](../../experiments/axis_costs.py)
- [`block_tests.py`](../../experiments/block_tests.py)
- [`edge_readings.py`](../../experiments/edge_readings.py)
- [`neighbor_modes.py`](../../experiments/neighbor_modes.py)
- [`pair_cuts.py`](../../experiments/pair_cuts.py)

## Ranks, products and support

**Lean**  [RankCeiling](../../lean/Conway99/RankCeiling.lean) · [MassSpread](../../lean/Conway99/MassSpread.lean)

**Notes**

- [Alternating triples](alternating_triples.md)
- [Cubic pencil](cubic_pencil.md)
- [Mass spread](mass_spread.md)
- [Norton products](norton_products.md)
- [Product forms](product_forms.md)
- [Rank ceiling](rank_ceiling.md)
- [Rank residual](rank_residual.md)
- [Spectral relations](spectral_relations.md)
- [Square channels](square_channels.md)
- [Tensor geometry](tensor_geometry.md)
- [Triangle products](triangle_products.md)
- [Vertex relations](vertex_relations.md)
- [Wedge differences](wedge_differences.md)
- [Wedge graph](wedge_graph.md)

## Incidence, transport and labels

**Lean**  [GridTrade](../../lean/Conway99/GridTrade.lean) · [LabelDimension](../../lean/Conway99/LabelDimension.lean) · [CrossingSpan](../../lean/Conway99/CrossingSpan.lean) · [WeightedTransfer](../../lean/Conway99/WeightedTransfer.lean)

**Notes**

- [Corner transfer](corner_transfer.md)
- [Crossing span](crossing_span.md)
- [Flag moves](flag_moves.md)
- [Forest transfer](forest_transfer.md)
- [Line rank](line_rank.md)
- [Odd walks](odd_walks.md)
- [Orbit lattice](orbit_lattice.md)
- [Plane transfer](plane_transfer.md)
- [Prism kernel](prism_kernel.md)
- [Prism moments](prism_moments.md)
- [Prism rank](prism_rank.md)
- [Reversal energy](reversal_energy.md)
- [Short marks](short_marks.md)
- [Signed transport](signed_transport.md)
- [Simultaneous crossings](simultaneous_crossings.md)
- [Square labelings](square_labelings.md)
- [Square transport](../square_transport.md)
- [Ternary fibers](ternary_fibers.md)
- [Ternary labels](ternary_labels.md)
- [Ternary rank](ternary_rank.md)
- [Transfer dimension](../transfer_dimension.md)
- [Transport energy](transport_energy.md)
- [Triangle forest](triangle_forest.md)
- [Triangle lifts](../triangle_lifts.md)
- [Triangle packing](triangle_packing.md)
- [Triangle slides](triangle_slides.md)
- [Weighted basis](weighted_basis.md)

## Method limits and earlier estimates

**Lean**  [KernelBarrier](../../lean/Conway99/KernelBarrier.lean) · [RankBarrier](../../lean/Conway99/RankBarrier.lean) · [EdgeCeiling](../../lean/Conway99/EdgeCeiling.lean)

**Notes**

- [Contact energy](contact_energy.md)
- [Contact filter](contact_filter.md)
- [Diagonal moves](diagonal_moves.md)
- [Disjoint squares](disjoint_squares.md)
- [Edge balance](edge_balance.md)
- [Edge gap](edge_gap.md)
- [Edge powers](edge_powers.md)
- [Edge rank](edge_rank.md)
- [Edge variance](edge_variance.md)
- [Joint trace](joint_trace.md)
- [Moment limits](moment_limits.md)
- [Rank barrier](../rank_barrier.md)
- [Ring patterns](ring_patterns.md)
- [Triangle energy](triangle_energy.md)

## Fixed comparison graphs

**Programs**

- [`sister_dimensions.py`](../../experiments/sister_dimensions.py)
- [`sister_graphs.py`](../../experiments/sister_graphs.py)

## Historical computations

The [archived programs](https://github.com/adambetka2/solved-conjectures/tree/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/) accompany the [earlier calculations](earlier_results.md#computations). The [current diagnostics](../../experiments/) include the scripts for the fixed examples.
