# Gauge digitization research roadmap

Status on 31 December 2026. A checked box denotes a **paper-level analytical milestone within the stated scope**, independently reviewed on paper, not a result verified by Lean or a completed continuum construction. Partial entries remain open; the full target is not weakened. Formal verification is separate.

## I. Mathematical foundations
- [x] Verify all fixed-lattice spectral counting proofs: independent analytical audits for SU(N) 2+1/3+1 and compact connected G 3+1, fixed broad energy, joint accuracy law/matter. Formalization elsewhere.
- [x] Verify general coherent compression theorem: reference marginal coherent high-energy test and projection upper.
- [ ] Establish exact leading spectral coefficients: known equivariant Weyl fixed positive scaled energy/high energy prior comparison (Küster–Ramacher), actual leading low-field coefficients/corrections not obtained. 
- [ ] **Partial:** Complete coupling-uniform propagation bounds: pure full-H weighted and distance bounds checked in a standalone Lean development, not native integration; actual QCD matter extension paper-level, physical refinement/truncation and arbitrary readouts not full.
## II. Continuum SU(N) Yang–Mills (2+1D)
- [x] Prove uniform complex saddle-point inverse estimates: actual equal-mesh source G3 plus stronger spatial-only no-log row, independent audit.
- [x] Establish nonlinear multiscale shell comparisons: same-bare trace ratio regular group chart/jet lock, spatial-only lower transfer, independent audit.
- [x] Prove short-period and aspect-ratio uniformity: paired β/2β, periods compatible divisible32, not arbitrary grids.
- [x] Establish conditional entropy lower bounds: exact gauge-covector cancellation and nonlinear conditional bits, true vacuum via density domination, Gibbs trace, no mass gap.
- [x] Close matching physical spectral and memory bounds: pure interacting fixed N,G,L, uniform compatible periodic refinement a≤η(L²/E)^(1/3), E≥E*, log N=Θ((LE)^(2/3)); fixed positive energy budget coherent ε cost Θ((LE/ε²)^(2/3)) with corresponding resolution. Not continuum construction, no coupled matter, not efficient. 
## III. Continuum SU(N) Yang–Mills and QCD (3+1D)
- [ ] **Partial:** Establish uniform multiscale large-field control: exact global exceptional distinguished-path survivor suppression/majority and arbitrary-B anchored hard first shell, higher-chaos Gaussian contraction and fixed-shape relative decoupling; collective moderate marks/actual inherited normalization open.
- [ ] **Partial:** Complete nonperturbative gauge renormalization: exact regular extended derivative remainder O(1/K), two stiffness marginal projection, irrelevant contraction, known one-loop coefficient audited scope, actual nonlinear hard sector and all-scale running open.
- [ ] **Partial:** Prove all-scale fermionic defect resummation: actual high nondegenerate determinant first shell arbitrary B, regular joint signed first-shell algebra conditional pure hypotheses; all-scale resummation remains open. Reflection-compatible block trees and nondegenerate high Wilson matter give joint seed/attached-hard-cluster rarity in the positive modified high marginal; the potentially signed low fermion determinant is not controlled by this result.
- [ ] **Partial:** Establish critical quark-mass renormalization: regular conditional mixed backward shooting and finite distinct renormalized mass spacing with progressive free reference, actual inherited class open.
- [ ] **Partial:** Complete coupled gauge–fermion block elimination: regular/free and first-shell high modes; actual coupled inherited elimination open.
- [ ] **Partial:** Establish physical-temperature partition-function bounds: fixed dimensionless terminal bounds and weak-g relative factorization; physical T=β/a uniform open.
- [ ] Prove matching continuum spectral counting bounds.
- [ ] Prove matching continuum quantum memory bounds.
- [ ] Derive exact leading coefficients and corrections (physical spectral/continuum; familiar one-loop beta is not this).
## IV. Constructive quantum simulation
- [ ] **Partial:** Construct efficient refinement-independent encoding and decoding: matching geometric frame fixed lattice, cutoff-uniform quantum frame and data count in 2+1; coarse microscopic-data/total memory gap.
- [ ] **Partial:** Establish controlled continuum vacuum preparation: finite-lattice adaptive actual pure ground certificate, no uniform actual gap requirement met; physical 2+1 interacting thermal-frame one-shell O(a), logarithmic time band, snapshot/outside parent response unresolved, coupled QCD vacuum not prepared.
- [ ] **Partial:** Construct optimal-memory real-time evolution algorithms: matching register and finite data count, arbitrary bounded energy reference states; data efficiency/classical workspace and arbitrary driven dynamics not full.
- [ ] Implement efficient physical observable measurements: some scalar phase pulse and probe/source results, no uniform efficient physical measurement theorem.
- [ ] **Partial:** Prove end-to-end computational complexity bounds: fixed-lattice polynomial work in inverse coupling/accuracy/time (vacuum inverse finite gap), no physical-refinement total work-space.
- [ ] **Partial:** Establish matching computational lower bounds: coherent information/rank lower solved for classes above; gate/time/work/state preparation lower not solved.

The compatible-grid physical counting argument and its limits are in [Physical capacity](physical_capacity.md) and [Physical shell](physical_shell.md). The [thermal frame](thermal_frame.md) distinguishes a finite quantum register and data requirement from end-to-end memory. No 3+1-dimensional continuum QCD count is claimed.
