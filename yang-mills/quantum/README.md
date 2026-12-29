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

**Digitization**

[Weak-coupling digitization](docs/weak_coupling_digitization.md) · [Lean formalization](lean/Digitization.lean) · [Statement audit](lean/Digitization/StatementAudit.lean)

**Further analytical digitization (paper-level, not Lean-verified)**

[Magnetic concentration](docs/magnetic_concentration.md) · [Local curvature compression](docs/curvature_compression.md) · [Mesoscopic fiber separation](docs/fiber_separation.md) · [Dressed reduction](docs/dressed_reduction.md) · [Euclidean-data simulation](docs/euclidean_simulation.md) · [Physical sources](docs/physical_sources.md) · [Holonomy rigidity](docs/holonomy_rigidity.md)

These notes establish scoped compact-Hamiltonian bounds and general operator constructions, with explicit limitations. The fixed-lattice curvature simulator requires a supplied encoded state; the physical-time simulator requires genuine vacuum data. The joint constant-total-memory, efficient-evolution and constructive-vacuum-preparation theorem at fixed physical scales remains open. None of these notes changes the Lean verification table.
