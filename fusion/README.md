# Fusion

The [manuscript](docs/fusion_paper.md) studies a local model of heat deposition. A controller observes one uncertain field offset and chooses one bounded correction. The main result gives the exact command range required to keep average power density bounded as the collector window and the transverse diffusion length shrink together.

The answer depends on how power enters the field. A prescribed line source can concentrate power at a tangency. Flux crossing the same line can have a vanishing density there. The model has no machine calibration.

- [Results and verification](docs/results.md) separates the paper from additional transport, sensing and control results.
- [Theorem index](docs/theorems.md) links the Lean proofs to their statements.
- [Literature comparison](docs/literature_audit.md) distinguishes established methods from the specific result under review.
- [Physical assumptions](docs/physical_relevance.md) examines alternative sources, force balance and actuator scales.

Run `lake build Fusion` from the repository root. The entry point is [Fusion.lean](lean/Fusion.lean).
