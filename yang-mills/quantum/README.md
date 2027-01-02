# Quantum rigidity and flexibility

[Quantum rigidity in 4D $`SU(N)`$ Yang–Mills](../lean/MassGap/QuantumRigidity/) extends the vacuum–thermal rigidity–flexibility framework to all $SU(N)$ ($N \ge 2$, including $SU(4)$ vs. $`U(1)`$).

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

**Physical information capacity**

[Finite-register Lean results and scope](docs/spectral_transfer.md#lean-verification) · [Statement and axiom checks](lean/Digitization/Capacity/Audit.lean)

The physical counting and continuum arguments in the notes below remain analytical.

[Original-link vacuum streaming](docs/vacuum_streaming.md) · [Coherent capacity](docs/coherent_capacity.md) · [Microscopic QCD capacity](docs/qcd_capacity.md) · [Physical QCD energy transfer](docs/qcd_energy_transfer.md) · [Gauge-covariant fermion blocks](docs/fermion_blocks.md)

**Fixed-lattice information capacity (analytical results; not Lean-verified)**

[Lattice capacity](docs/lattice_capacity.md) · [Accuracy capacity](docs/accuracy_capacity.md) · [Leading spectral coefficients](docs/spectral_coefficients.md) · [Geometric encoding](docs/geometric_encoding.md) · [Filtered dynamics](docs/filtered_dynamics.md) · [Euclidean data and vacuum preparation](docs/euclidean_data.md)

The matching weak-coupling and accuracy laws hold for fixed finite lattices and the stated dimensionless energy windows. The real-time construction uses buffered Euclidean matrix data. Its classical work and adaptive pure vacuum preparation do not establish efficient physical refinement or constant total memory.

**Propagation and terminal bounds**

[Coupling-scaled propagation](docs/propagation.md) · [Fixed-temperature matter pressure](docs/thermal_pressure.md) · [Fermion defect factorization](docs/fermion_defects.md) · [Energy-constrained locality](docs/energy_locality.md) · [Temporal transfer](docs/temporal_transfer.md) · [Terminal gauge pressure](docs/terminal_pressure.md) · [Baryon screening](docs/baryon_screening.md) · [Odd spatial spectrum](docs/odd_spectrum.md)

**Regular-shell analytical estimates and inherited proof gaps**

[Replica determinants](docs/replica_determinants.md) · [Compact core inheritance](docs/core_inheritance.md) · [Regular marginal flow](docs/marginal_flow.md)

[Regular classical refinement](docs/classical_refinement.md) · [Symmetric fermion blocking](docs/fermion_symmetry.md) · [Regular quantum shells](docs/regular_quantum.md) · [Compact sector energy](docs/core_energy.md) · [Coupled regular running](docs/coupled_running.md) · [Physical counting corrections](docs/counting_corrections.md) · [Fermion regulator and flavour flow](docs/fermion_regulator.md)

The regular classical construction uses the corrected single-offset 4D free saddle, exact cubic Bianchi reduction and fixed-radius nested stationary branches. The coherent fermion contact block preserves charge conjugation and temporal/spatial reflection in the symmetric scheme. The regular loop source has an O(g²) bound and compact high-mode joint estimates are uniform in an added local hard penalty at regular retained fields. Shape-normalized rough births and transport of old signed sectors are assembled in the [finite-horizon compact normalization proof draft](docs/compact_normalization.md), with [compact ownership](docs/compact_ownership.md) and [source maturation](docs/source_maturation.md). The draft concerns the compatible weak-coupling lattice horizon. Its shooting argument assumes matching of the regular determinant to the local projector, uniform interval bounds on the one-loop discrepancies and the regularity estimates listed in the statement. These inputs and the compact induction require verification. The physical-temperature signed pressure, counting coefficient and corrections remain open or conditional on the actual pressure and variance estimates.

[Compact blocking geometry](docs/compact_geometry.md) · [Positive concentration](docs/positive_concentration.md) · [Wilson contact positivity](docs/contact_positivity.md) · [Compact restoration](docs/compact_restoration.md)

[Wilson action under repeated blocking](../proofs/blocking-energy/PROOF.md) is verified in Lean. For a fixed blocking map on four-dimensional $SU(N)$ fields, the total action bound is uniform in depth for compatible periodic fields and for summable action on $\mathbb Z^4$. The local bound applies to arbitrary fields. It does not control normalized probabilities or signed weights.

The compact restoration note derives finite-window normalization identities, symmetric local selection, a joint long-range compensator and current-marginal absolute continuity with singular old history kernels. The uniform compact induction, including failed and mismatched branches, remains the normalization gate.

[Local shape inverse](docs/shape_inverse.md) · [Held wall and pair retirement](docs/held_wall.md) · [Absolute selected Gaussian tails](docs/selected_tails.md) · [Positive Wilson star elimination](docs/wilson_stars.md) · [Continuum construction and thermal trace interface](docs/continuum_interface.md)

The new analytical notes give a connected normalized inverse for admitted order-one shape changes, a fixed-pitch local held-wall reference and chronological pair absorption, direct selected-Gaussian tail and density-derivative estimates, and finite-stage recovery of strong graph weights. The Wilson star result is a separate finite Euclidean calculation. The thermal interface extracts a pressure squeeze from the November verified Wilson history activity bounds and identifies the same-bare rectangular transfer gap. These are not Lean-verified here; formalization should preserve their stated local hypotheses and distinguish them from the unresolved complete compact-history induction.

The static compact estimates give a direct random-anchor bound, a fixed-connector obstruction, repeated-map raw energy witnesses and an exact selected Haar coordinate substitution. Positive ordinary high laws have joint normalized concentration; the noncommuting Gaussian reference is separate. The full Wilson contact determinant is positive in the stated normalized contact split. The localized negative-mass correction gives a positive coercive reference and an absolute determinant-removal budget, not a signed lower bound. The odd spatial-transfer spectrum proof draft is at fixed cutoff; its gap does not bound relative odd multiplicity.

**Physical-scale analytical results and proof candidates**

[Physical gauge-field capacity in two spatial dimensions](docs/physical_capacity.md) · [Buffered physical-probe preparation](docs/physical_preparation.md) · [Spatial Fourier saddle](docs/spatial_saddle.md) · [Physical shell](docs/physical_shell.md) · [Thermal frame](docs/thermal_frame.md) · [Spectral and register transfer](docs/spectral_transfer.md) · [Bounded magnetic probes](docs/bounded_probes.md) · [Research roadmap](docs/research_roadmap.md)

The compatible-grid 2+1-dimensional pure $SU(N)$ matching physical counting and coherent memory argument has been independently reviewed at paper level. Preparation and physical continuum identification remain open; the independent 3+1-dimensional QCD results do not assume this count. None of these paper-level statements is added to the verified Lean results.

**Digitization**

[Weak-coupling digitization](docs/weak_coupling_digitization.md) · [Lean formalization](lean/Digitization.lean) · [Statement audit](lean/Digitization/StatementAudit.lean)

**Physical-scale digitization ([PR #50](https://github.com/adambetka2/solved-conjectures/pull/50))**

[Magnetic concentration](docs/magnetic_concentration.md) · [Local curvature compression](docs/curvature_compression.md) · [Mesoscopic fiber separation](docs/fiber_separation.md) · [Dressed reduction](docs/dressed_reduction.md) · [Euclidean-data simulation](docs/euclidean_simulation.md) · [Physical sources](docs/physical_sources.md) · [Holonomy rigidity](docs/holonomy_rigidity.md)

These analytical notes are not Lean-verified. The local curvature simulator takes an encoded initial state as input. The physical-time simulator requires vacuum data. The [research roadmap](docs/research_roadmap.md) tracks the remaining work on vacuum preparation, memory and runtime under lattice refinement.
