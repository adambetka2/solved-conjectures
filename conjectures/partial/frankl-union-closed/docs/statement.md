# Frankl's union-closed sets conjecture

For a finite family $F$ of distinct sets containing a nonempty member, suppose $A\cup B\in F$ whenever $A,B\in F$. The target is the existence of an element $x$ with
$$2\left|\{A\in F:x\in A\}\right|\ge |F|.$$
The empty set can belong to $F$. No separation assumption is made. The ground type is arbitrary. In particular this covers the finite ground sets of [Bruhn and Schaudt](https://arxiv.org/pdf/1309.3297#page=1). Even with infinite members one can retain a witness to nonemptiness and a distinguishing coordinate for each pair of members.

[ProofAtlas 500](https://www.proofatlas.ai/open-problems/#problem-frankl-union-closed-sets-conjecture) ranks this question 279 and the [Famous 100](https://www.proofatlas.ai/open-problems/famous/#problem-frankl-union-closed-sets-conjecture) ranks it 38 in the editions checked on 29 December 2026. These list the problem as open. The [December resampling argument](https://hexagonmath.org/pdf/2612.01607v1) reports a lower bound above 0.40168. The gap to one half remains. Full power sets attain one half, so a proof determines the optimal universal frequency.

## Proposed argument

Project away one coordinate. The fibers have one or two members. Retain their multiplicities when lifting every frequency from the image. Compare the residuals of the resulting counting identities at different coordinates, using the fact that unions must commute with every projection. Look for an incompatibility between all frequencies being below half and the simultaneous conditions on the double fibers of a minimal counterexample. The comparison is motivated by the formal adjoint in [metric inversion](../../../solved/gromov-42-infinitesimal-inversion/PROOF.md), the obstruction in [controlled curvature](../../../solved/gromov-3a-controlled-curvature/PROOF.md), the conditional projections in the [Wilson square argument](../../../../yang-mills/proofs/square-gap/PROOF.md) and the [DP coloring expansion](../../../solved/kaul-mudrock-dp-coloring/PROOF.md). These papers do not supply a theorem implying this conjecture.

## Lean lock

[Frankl.Conjecture](../lean/Frankl/Statement.lean) quantifies over a type and a finset of subsets. Mathlib's `SupClosed` specializes to pairwise union closure. The cardinality on the right counts each containing member once. The statement compiled with `lake build Frankl`. Its SHA-256 at the independent statement audit was `d3d5cc8f788ef8f71805a283f95a5ec9dcdb0cd66dd80301fd42076ad636fa95`. The reviewer saw only the statement, definitions and sources. The empty family and the family consisting solely of the empty set are excluded by the nonempty-member hypothesis. No integrality convention for odd cardinality is needed.
