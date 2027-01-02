# Differential geometry, nonlinear PDEs, and Yang–Mills

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the ideas and proving is of course done by the models: astra 6.3, neon, and fable/opus 5.6. Whatever SoTa is available for a mere peasant like me.

## Results

Solutions to open problems, extensions and corpus proofs formalized in Lean. Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [**Gromov 42** · Infinitesimal inversion of metric induction](conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md) & [2023 generic invertibility prediction](conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md#generic-immersions) | ✅ | [**Gromov 45** · Entire differential powers (p ≥ 2)](conjectures/solved/gromov-45-entire-differential-powers/PROOF.md) | ✅ |
| [**Gromov 77** · Infinitesimal inversion for Euclidean targets](conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md#euclidean-specialization-and-item-77) | ✅ | [**Gromov 59** · Polynomial and entire weighted powers (p ≥ 3)](conjectures/solved/gromov-59-weighted-differential-powers/PROOF.md) | ✅ |
| [**Chatterjee 5.1** · 4D SU(2) radial limit refuted at strong coupling](yang-mills/lean/MassGap/PlaquetteDecay/Anisotropy.lean#L1772) | ✅ | [**Gromov 60** · Entire polynomial Nash twist (p ≥ 2)](conjectures/solved/gromov-60-entire-nash-twist/PROOF.md) | ✅ |
| [**Kaul–Mudrock Q7** · DP coloring disproof](conjectures/solved/kaul-mudrock-dp-coloring/PROOF.md) | ✅ | [**Gromov 44** · Smooth and analytic minimum on the plane](conjectures/solved/gromov-44-minimum-power-width/PROOF.md) | ✅ |
| [**Blackstone–Miller–Mitchell 1.9–1.10** · Pearcey integral](conjectures/solved/pearcey-benjamin-ono-string-equation/PROOF.md) | ✅ | [**De Leo** · Formal homotopy classes on Tⁿ (all n ≥ 3)](conjectures/solved/de-leo-formal-homotopy-classes/PROOF.md) | ✅ |
| [**von Kármán** · Strain correction on compact sets (smooth variant)](conjectures/solved/lewicka-von-karman-strain-flexibility/PROOF.md) | ✅ | [**De Leo** · k-free maps on T² (all k ≥ 7)](conjectures/solved/de-leo-k-free-tori/PROOF.md) | ✅ |
| [**Gromov 3.A** · Controlled curvatures (subfreedom disproved)](conjectures/solved/gromov-3a-controlled-curvature/PROOF.md) | ✅ | [**De Leo** · Cross-free maps (2,3)](conjectures/solved/de-leo-formal-homotopy-classes/lean/HomotopyClasses/Add.lean#L24) & [(3,3) (extension)](conjectures/solved/de-leo-cross-free-odd-tori/PROOF.md) | ✅ |
| [**Kružík–Riva 2.1** · Membrane pressure](conjectures/solved/kruzik-riva-membrane-pressure/PROOF.md) | ✅ | [**DP nonpolynomiality** · k-fold extension (k ≥ 1)](conjectures/solved/dp-kfold-color-functions/PROOF.md) | ✅ |
| [**Buoso–Freitas** · Clamped rectangles](conjectures/solved/clamped-plate-rectangles/PROOF.md) | ✅ | [**DP nonpolynomiality** · Hypergraph extension (r ≥ 3)](conjectures/solved/dp-hypergraph-color-functions/PROOF.md) | ✅ |
| [**Gromov 55** · Elliptic surfaces (disproved on Bolza)](conjectures/solved/gromov-55-elliptic-surfaces-bolza/PROOF.md) | ✅ | [**Duhamel–Cazenave** · Spectral corpus (13 inequalities, 18 controls)](conjectures/solved/duhamel-cazenave-spectral-graphs/PROOF.md) | ✅ |
| [**Mitter** · Affine multipliers in Euclidean estimation algebras](conjectures/solved/mitter-conjecture/PROOF.md) | ✅ | | |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| [**Formal-adjoint multiplier skip** & Nash–Moser engine](frameworks/methods/README.md) | ✅ | [**SU(N)** · Lie algebra and Casimir identities](yang-mills/lean/MassGap/QuantumRigidity/SUNAlgebra.lean) | ✅ |
| [**Metric inversion and openness** · Sharp joint threshold](conjectures/partial/gromov-77-microflexibility/PROOF.md) | ✅ | [**SU(N)** · Conditional virial](yang-mills/lean/MassGap/QuantumRigidity/GeneralVacuum.lean) and [thermal bounds](yang-mills/lean/MassGap/QuantumRigidity/ThermalVacuum.lean) | ✅ |
| [**Higher-order PDEs** · Differential Waring and Monge–Ampère](conjectures/partial/gromov-higher-order-pde/PROOF.md) | ✅ | [**SU(N)** · Center wells](yang-mills/lean/MassGap/QuantumRigidity/SignedResponse.lean) and [cyclic flux sectors](yang-mills/lean/MassGap/QuantumRigidity/ZNFluxThermal.lean) | ✅ |
| [**DP coloring** · Finite quotients and least quasiperiod 8](conjectures/partial/dong-yang-dp-undecidability/PROOF.md) | ✅ | [**SU(N)** · Holonomy](yang-mills/lean/MassGap/QuantumRigidity/GraphHolonomy.lean) and [Bianchi obstructions](yang-mills/lean/MassGap/QuantumRigidity/GTGRigidityFlexibility.lean) | ✅ |
| [**Reverse Burnett** · Frequency selection and weak limits](conjectures/partial/huneau-luk-reverse-burnett/PROOF.md) | ✅ | [**SU(N)** · Coupling flow and plaquette Hessians](yang-mills/lean/MassGap/QuantumRigidity/CouplingFlowStrain.lean) | ✅ |
| [**Einstein shrinking-ball cost** & Borsuk–Ulam obstruction](frameworks/constraints/README.md) | ✅ | [**SU(N)** · Single-link energy bounds](yang-mills/proofs/link-energy/PROOF.md) | ✅ |
| [**Fusion** · Magnetic control of local heat deposition](frameworks/fusion/README.md) | ✅ | [**SU(N)** · Trace Poisson equation](yang-mills/lean/MassGap/QuantumRigidity/SUNPlaquettePoisson.lean) and [plaquette commutator](yang-mills/lean/MassGap/QuantumRigidity/SUNPlaquetteCommutator.lean) | ✅ |
| [**Yang–Mills**](yang-mills/README.md) · [4D SU(2) lattice gap, uniform in the volume, for β ≤ 0.6](yang-mills/proofs/square-gap/PROOF.md) | ✅ | [**SU(N)** · Strong-coupling plaquette variance](yang-mills/proofs/plaquette-variance/PROOF.md) | ✅ |
| [**SU(2)** · Wilson Gram bounds](yang-mills/proofs/wilson-gram/PROOF.md) | ✅ | [**SU(N)** · Periodic physical vacuum and compact resolvent](yang-mills/proofs/physical-vacuum/PROOF.md) | ✅ |
| [**SU(2)** · Plaquette cutoff dimension](yang-mills/proofs/electric-packets/PROOF.md) | ✅ | [**SU(N)** · Multi-link energy](yang-mills/quantum/docs/weak_coupling_digitization.md#energy-on-a-set-of-links) and [charged matter](yang-mills/quantum/docs/weak_coupling_digitization.md#charged-matter) | ✅ |
| [**SU(2)** · Vacuum cost of spatial blocking](yang-mills/proofs/vacuum-blocking/PROOF.md) | ✅ | [**SU(N)** · Weak-coupling digitization bounds](yang-mills/quantum/docs/weak_coupling_digitization.md#electric-concentration-and-propagation) | ✅ |
| [**SU(4)** · Local rigidity and conditional band bounds](yang-mills/lean/MassGap/QuantumRigidity/SU4LocalRigidity.lean) | ✅ | [**SU(N)** · Almost commuting matrices and boundary packing](yang-mills/quantum/docs/weak_coupling_digitization.md#matrix-geometry) | ✅ |
| [**Gromov 75** · Local conformal decompositions and weighted pullbacks](conjectures/partial/gromov-75-conformally-flat/PROOF.md) | ✅ | | |

## Conway’s 99-graph

**Open.** Any strongly regular graph with parameters (99, 14, 1, 2) must satisfy these bounds, even if its only automorphism is the identity.

| Invariant | Lean bound | Method |
| :--- | :--- | :--- |
| [Mixed square-space dimension](conway-99/PROOF.md#current-bounds) | 290 ≤ m ≤ 716 | [Period ranks](conway-99/lean/Conway99/EdgeEight.lean#L478) and [quadratic forms](conway-99/lean/Conway99/TipCeiling.lean#L97) |
| [Primitive dimension](conway-99/lean/Conway99/SquareSplit.lean#L79) | 59 ≤ m − 231 ≤ 485 | Triangle rotations |
| [Period and edge-kernel dimensions](conway-99/lean/Conway99/BalancedPeriods.lean#L105) | p ≤ 426, k ≤ 8 | Rank identity m + k = 298 + p |
| [Triangular prisms](conway-99/docs/archive/grid_trade.md) | P ≤ 849 | [Grid and uncovered-square counts](conway-99/lean/Conway99/GridTrade.lean#L127) |

The [three prism inequalities](conway-99/lean/Conway99/GridTrade.lean#L115) alone allow every P from 0 to 849. [Prior work and the prism-free case](conway-99/docs/literature_status.md#what-a-prism-bound-can-prove)

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [yang-mills/statement/clay-statement](yang-mills/statement/clay-statement/README.md) retain their original `LICENSE` and `NOTICE`.

If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized proofs), please credit **Adam Betka** ([adambetka.com](https://adambetka.com/) · [X @lowgmath](https://x.com/lowgmath)) and cite via [CITATION.cff](CITATION.cff) (or GitHub's **Cite this repository**).
