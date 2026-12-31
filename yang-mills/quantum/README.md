# Quantum rigidity and flexibility

[Quantum rigidity in 4D $SU(N)$ Yang–Mills](../lean/MassGap/QuantumRigidity/) extends the vacuum–thermal rigidity–flexibility framework to all $SU(N)$ ($N \ge 2$, including $SU(4)$ vs. $U(1)$).

[Dynamical GTG](lean/Gromov/Quantum/GTG.lean) · [Proofs](lean/) · [Experiments](experiments/) · [Data](data/)

**Discrete models**

[Cone](lean/Gromov/Quantum/Cone.lean) · [Currents](lean/Gromov/Quantum/Currents.lean) · [Odd](lean/Gromov/Quantum/Odd.lean) · [Polarization](lean/Gromov/Quantum/Polarization.lean) · [Plaquettes](lean/Gromov/Quantum/Plaquettes.lean) · [Neutral purity](lean/Gromov/Quantum/NeutralPurity.lean)

**Response**

[Interactions](lean/Gromov/Quantum/Interactions.lean) · [Gaussian bridge](lean/Gromov/Quantum/GaussianBridge.lean) · [Local sweep](lean/Gromov/Quantum/LocalSweep.lean) · [Response comparison](lean/Gromov/Quantum/ResponseComparison.lean)

**Vacuum**

[Vacuum balance](lean/Gromov/Quantum/VacuumBalance.lean) · [Vacuum jet](lean/Gromov/Quantum/VacuumJet.lean) · [Softening](lean/Gromov/Quantum/Softening.lean)

**Lattice limits**

[Refinement](lean/Gromov/Quantum/Refinement.lean) · [Spatial average](lean/Gromov/Quantum/SpatialAverage.lean)

**Flux and temperature**

[Flux pair](lean/Gromov/Quantum/FluxPair.lean) · [Trace bands](lean/Gromov/Quantum/TraceBands.lean) · [Rapidity](lean/Gromov/Quantum/Rapidity.lean) · [Thermal](lean/Gromov/Quantum/Thermal.lean) · [Thermal response](lean/Gromov/Quantum/ThermalResponse.lean) · [Thermal scale](lean/Gromov/Quantum/ThermalScale.lean)

**Wilson transfer and link energy**

[Wilson Gram bounds](../proofs/wilson-gram/PROOF.md) · [Electric packets](../proofs/electric-packets/PROOF.md) · [Spatial blocking](../proofs/vacuum-blocking/PROOF.md) · [Link energy](../proofs/link-energy/PROOF.md) · [Plaquette variance](../proofs/plaquette-variance/PROOF.md)

**Physical information capacity (analytical results; not Lean-verified)**

[Original-link vacuum streaming](docs/vacuum_streaming.md) · [Coherent capacity](docs/coherent_capacity.md) · [Microscopic QCD capacity](docs/qcd_capacity.md) · [Physical QCD energy transfer](docs/qcd_energy_transfer.md) · [Gauge-covariant fermion blocks](docs/fermion_blocks.md)

**Physical-scale proof candidates**

[Physical gauge-field capacity in two spatial dimensions](docs/physical_capacity.md) · [Buffered physical-probe preparation](docs/physical_preparation.md)

The latter two notes record the unchecked, source-dependent 2+1-dimensional counting and preparation constructions. The independent 3+1-dimensional QCD results do not rely on them. None is added to the verified Lean results.

**Digitization**

[Weak-coupling digitization](docs/weak_coupling_digitization.md) · [Lean formalization](lean/Digitization.lean) · [Statement audit](lean/Digitization/StatementAudit.lean)
