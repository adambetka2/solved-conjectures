# Problem selection

28 December 2026 · Repository snapshot `d3bc132a` · Research assessment

The [ProofAtlas 500](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json) and [Famous 100](https://www.proofatlas.ai/data/open-problems/top100-famous-2026-10-07-reader-v2-importance-status-11.json) share 70 problem IDs. The 30 extra entries include Conway and Moore. I screened titles across 530 IDs, then compared selected statements with the repository. Numbers below refer to these editions, with F for fame. This is a relative ranking for a complete solution using existing work. It is neither a fresh verification of the Lean builds nor a complete priority search for each problem.

## 1. Conway's 99-graph · F61

Does a strongly regular graph with parameters (99,14,1,2) exist? This is the best first project because the repo has both an exact finite formulation and constraints that apply even to a graph with trivial automorphism group. The [rooted reduction](https://arxiv.org/abs/2608.11211) leaves 84 vertices of internal degree 12. The [Lean equivalence](../conjectures/partial/conway-99-graph/lean/Conway99/HangingModel.lean) is `hangingGraph_isStronglyRegular_iff`. The [reverse construction and symmetry cases](../conjectures/partial/conway-99-graph/PROOF.md) explain the scope. Neither the order-two nor the order-three search covers an asymmetric graph.

[GridTrade.lean](../conjectures/partial/conway-99-graph/lean/Conway99/GridTrade.lean) gives `prism_cap`, at most 849 pairs of disjoint triangles joined by three edges. That number is an upper bound on a statistic, not a count of remaining graphs. To see the limitation, put the prism, grid and uncovered-square counts at (0,0,2079). These numbers satisfy `prism_balance`, `prism_grid_bound`, `prism_uncovered_bound` in [PrismBounds.lean](../conjectures/partial/conway-99-graph/lean/Conway99/PrismBounds.lean) and also `grid_trade`. This is just an arithmetic test of four inequalities. It says nothing about realizability.

**Disproof strategy.** Follow the [square transport equations](../conjectures/partial/conway-99-graph/docs/square_transport.md). Seek incompatible consequences of the graph axioms for the signed transport kernel without assuming any automorphisms. Rule 4.8 bans brute force.

## 2. Vertex-transitive expander cutoff · 417

For every growing family of finite connected vertex-transitive graphs with uniformly bounded degree and spectral gap bounded below, must rate-one simple random walk have total-variation cutoff? [Salez, Corollary 2 and Conjecture 1](https://arxiv.org/pdf/2307.10066#page=6) reduce this to varentropy of order smaller than the square of log graph size at each fixed mixing level. [Other work](https://itsdavis.com/solved-conjectures/results/transitive-expander-cutoff/) treats extra symmetries and prescribed starting vertices. The latter examples do not disprove this conjecture.

[LeftRight.lean](../conjectures/partial/vertex-transitive-expander-cutoff/lean/ExpanderCutoff/LeftRight.lean) gives `weakly_symmetric_varentropy_bound` under extra symmetry. For the full problem, use `varentropy_le_local_kl_bihari` in [Parabolic.lean](../conjectures/partial/vertex-transitive-expander-cutoff/lean/ExpanderCutoff/Parabolic.lean). Starting at time 1, the [Fisher bound](../conjectures/partial/vertex-transitive-expander-cutoff/lean/ExpanderCutoff/FisherHarnack.lean) and nonnegative entropy production control the integrated positive drift by O(t) at bounded degree. It enters under a square root. The other term enters linearly.

**First test.** At mixing time t of order log N, seek
```math
\int_1^t \sqrt{\operatorname{Var}_{p_u}(R_u)}\,du=o(t),
```
where R is local relative entropy production under the heat kernel p. Try bounding the integral of the variance by entropy dissipation plus a sublinear error, then use Cauchy–Schwarz. This is a proposed sufficient estimate. Failure would eliminate this route alone. The [path argument](../conjectures/partial/vertex-transitive-expander-cutoff/docs/transitive_cutoff.md) already identifies why disjoint increments and the four-time inequality alone are insufficient. Any proof must use additional structure. The initial bound, asymptotics and sequence-level cutoff implication still need assembly in Lean. A counterexample would require a transitive family violating the actual cutoff criterion.

## 3. Moore graph of degree 57 · F100

The [diameter-two question](https://arxiv.org/abs/2610.04815) asks for parameters (3250,57,0,1). The general spectral projection inequalities in the [Conway work](../conjectures/partial/conway-99-graph/PROOF.md) transfer. Triangles disappear, taking the prism bounds with them. Around a root there are 57 independent branches of 56 second neighbours each. Between two branches each vertex must have exactly one neighbour, by the unique common neighbour condition with the other branch's parent. Thus the unknowns are perfect matchings. A useful advance would be a global compatibility obstruction among these permutations beyond individual short-cycle exclusions. Defer until a method survives the loss of triangles.

## Long-term physics program · 2 / F6

[Yang–Mills existence and mass gap](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) requires a nontrivial continuum theory for every compact simple gauge group. [SquareGap.lean](../yang-mills/proofs/square-gap/lean/SquareGap.lean) gives `wilson_volume_gap` for SU(2) at fixed positive time spacing and β between 0 and 3/5. Uniformity in volume leaves dependence on the spacing and coupling. First obtain physical decay along an actual refinement trajectory with a positive lower bound independent of refinement. Separately construct nontrivial limiting fields, verify the [continuum requirements](../yang-mills/lean/MassGap/ContinuumTarget/Target.lean) and extend the group range. Raising a fixed coupling threshold alone does not give that limit.

## Other comparisons

| Target | Relevant tools | Missing step |
|---|---|---|
| Haldane 54 / F82 | Spectral estimates and finite-volume comparisons | A bound for the isotropic Heisenberg Hamiltonian uniform in length for each integer spin beyond spin one, plus the full half-integer conclusion. The [Atlas entry](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json) distinguishes the periodic spin-one result. |
| List edge coloring 316 | [DP cover counts](../conjectures/solved/dp-kfold-color-functions/PROOF.md) | Guarantee a coloring for every list assignment on line graphs at exactly the ordinary chromatic index. Eventual count estimates miss this threshold. |
| Stanley trees 458 | Graph coloring counts | Reconstruct the tree from its chromatic symmetric function. Ordinary color counts discard the partition data, and arbitrary covers supply information the premise never gives. |
| Strong Chern 346 | [Metric inversion](../conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md) and [jet methods](../frameworks/methods/README.md) | Force constant principal curvatures globally from minimality and constant scalar curvature. Generic local solvability gives no such identity on every closed hypersurface. |
| Filling area 254 | [Gromov 3.A](../conjectures/solved/gromov-3a-controlled-curvature/PROOF.md) | A sharp intrinsic area lower bound under boundary-distance constraints. The five-manifold obstruction uses subfreedom in Euclidean dimension 20. |
| BKL 19 | [Einstein frequency selection](../conjectures/partial/huneau-luk-reverse-burnett/PROOF.md) | Control nonlinear evolution into a generic spacelike singularity and prove pointwise oscillatory asymptotics. |
| MHD 74 and Lions 227 | [Fusion control](fusion_control.md) and local inversion | MHD requires global bounds for arbitrary smooth data, including zero magnetic field. Lions requires a boundary-supported control driving arbitrary data to zero in arbitrarily short time. Neither estimate follows from local control of heat deposition. |

The ranking would change if a general dissipation estimate appeared for 417, or if the signed transport approach stalled. No direct implication from 3.A or 42 to a ranked problem was identified.
