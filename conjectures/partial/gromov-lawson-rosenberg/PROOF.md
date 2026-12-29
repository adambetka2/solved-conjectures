# Finite Gromov–Lawson–Rosenberg

## Statement

For every finite group $G$, every integer $n\ge 5$, and every closed connected smooth spin $n$-manifold $M$ with fundamental group identified with $G$, is the following equivalence true?

$$
\bigl(\exists\text{ smooth Riemannian metric }g\text{ on }M,\quad
                \forall x\in M,\ R_g(x)>0\bigr)
\quad\Longleftrightarrow\quad
\alpha_G(M)=0\in KO_n(C^*_{r,\mathbb R}G).
$$

Here $\alpha_G(M)$ is the real spin Dirac index of the universal cover, equivalently the assembly of the periodic image of the spin fundamental class pushed along its classifying map. The target is [ProofAtlas 500, no. 244](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-gromov-lawson-rosenberg-conjecture-for-finite-fundamental-groups), the finite-group spin case of [Rosenberg, slides 5–10](https://www.math.umd.edu/~jmr/LawsonConf.pdf#page=6).

## Status

Open in this project. The forward implication is Rosenberg's index obstruction. The converse asks for a metric on $M$ itself. The [stable criterion](https://arxiv.org/abs/2612.11678) allows products with Bott manifolds. The [calculation for two cyclic groups of order four](https://arxiv.org/abs/2408.07895) concerns a specific group. A proof would classify existence in the stated class. A single failure of sufficiency would disprove the conjecture.

## Candidate

The supplied research draft *The normal circle in scalar curvature surgery* (29 December 2026, §§2, 8) proposes spin surgeries on five disjoint circles representing $3e_i$ in the five-torus. The candidate has $G=(\mathbb Z/3)^5$. Its toral pairing modulo three survives surgery. The draft argues that its real index vanishes by spin bordism over $BG$ and the absence of parallel spinors on the corresponding flat torus cover. The missing statement is that **every** smooth metric on this manifold fails to have everywhere positive scalar curvature. This would give a case of [Gromov and Hanke, Conjecture 4.6](https://sigma-journal.com/2024/069/sigma24-069.pdf#page=12).

The proposed attack is to use the deck action to select a nonpositive test on the two-belt exterior whose trace has zero average on each normal circle, or to obtain a global obstruction by cutting along mod-three dual cycles. In the first route the required sign is that of Corollary 10(2) for every positive-scalar-curvature metric on the threefold cover. The unrestricted Robin form and the negative tests on reverse caps do not supply that sign.

## Lean status

**Partial result.** The [locked statement](lean/FiniteGLR/Statement.lean) is `FiniteGLR.Conjecture`. It quantifies over each metric, its spin atlas and a simply connected covering with a specified isomorphism onto the deck group. The positive metric is existential and need not equal the metric defining the Dirac operator. Index zero is expressed in the finite-group equivariant real Clifford kernel model. [Index conventions and proof](docs/index.md) explains the interpretation and its verification boundary.

* [`FiniteGLR.compact_kernel`](lean/FiniteGLR/KernelSamples.lean) proves finite dimensionality of the whole space of smooth harmonic spinors on any compact covering in the [kernel statement](lean/FiniteGLR/KernelStatement.lean), in every dimension.
* [`FiniteGLR.odd_five_index`](lean/FiniteGLR/FiniteCover.lean) proves that for every finite odd-order group and every closed connected smooth spin five-manifold with that deck group the kernel model has index zero. It takes no assumption on the dimension of the kernel or the sign of the curvature.
* [`FiniteGLR.Conjecture.toral_psc`](lean/FiniteGLR/FiniteCover.lean) **assumes the conjecture** and deduces the existence of a positive-scalar-curvature metric for every such manifold with deck group $(\mathbb Z/3)^5$.
* [`FiniteGLR.normalAverage_vanishes_iff`](lean/FiniteGLR/NormalCircle.lean) characterizes which finite deck sums annihilate all local normal-circle averages. [`FiniteGLR.Collar.sharp_costs` and `FiniteGLR.Collar.twisted_threshold`](lean/FiniteGLR/CollarEnergy.lean) solve the one-dimensional minimization for a real frequency. See [the normal circle](docs/normal_circle.md).
* [`FiniteGLR.Collar.cylinder_costs`, `projected_costs` and `twist_criterion`](lean/FiniteGLR/PureMode.lean) give the full two-variable minima and classify which unit phases admit a negative test vanishing at the outer edge. [`FiniteGLR.Collar.meridian_criterion`](lean/FiniteGLR/Meridian.lean) characterizes the exceptional twists for the algebraic exterior and filling map.
* [`FiniteGLR.Collar.Bipolar.separation`](lean/FiniteGLR/ProjectedEnergy.lean) exhibits a negative antiperiodic test while all projected periodic tests of positive mass have quotient at least the positive constant potential on the same pair of circular cuts. See [two circles](docs/two_circles.md) for the exact planar model and the restriction on the radii.

The construction of the manifold, its spin structure and its toral cup pairing in the draft have no Lean proof here. In particular there is no theorem proving nonexistence of a positive metric on that manifold, or either direction of the general equivalence. There is no priority claim for the index computation. See [sources and searches](docs/literature.md).

## Verification

Run the following from the repository root with the pinned toolchain.

```sh
lake build FiniteGLR
sh scripts/run.sh FiniteGLR conjectures/partial/gromov-lawson-rosenberg/lean/FiniteGLR none
```

The [audit](lean/FiniteGLR/Audit.lean) lists the roots for the axiom scan and kernel export. Independent readers compared the target, kernel, index, deck and interval statements against their respective sources without reviewing the proofs first.

On 29 December 2026 the full run checked 51 theorem roots using only `propext`, `Classical.choice` and `Quot.sound`. The Lean paranoid, con-leche, con-ron and default kernels accepted the export.
