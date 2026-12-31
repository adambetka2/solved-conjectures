# Differential geometry, nonlinear PDEs, and Yang–Mills

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the ideas and proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

## Results

Fully verified resolutions of previously open problems from the published literature. Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [Kaul–Mudrock Q7 · DP coloring disproof](conjectures/solved/kaul-mudrock-dp-coloring/) | ✅ | [Gromov 60 · Entire polynomial Nash twist (p ≥ 2)](conjectures/solved/gromov-60-entire-nash-twist/) | ✅ |
| [Gromov 55 · Elliptic surfaces (disproved on Bolza)](conjectures/solved/gromov-55-elliptic-surfaces-bolza/) | ✅ | [k-Fold](conjectures/solved/dp-kfold-color-functions/) & [Hypergraph](conjectures/solved/dp-hypergraph-color-functions/) DP color functions (k ≥ 1, r ≥ 3 non-poly) | ✅ |
| [De Leo · k-free maps on T² (all k ≥ 7)](conjectures/solved/de-leo-k-free-tori/) | ✅ | [Duhamel–Cazenave spectral corpus (31/31 inequalities & controls)](conjectures/solved/duhamel-cazenave-spectral-graphs/) | ✅ |
| [Gromov 45 · Entire differential powers (p ≥ 2)](conjectures/solved/gromov-45-entire-differential-powers/) | ✅ | [De Leo · Cross-free maps (2,3) & (3,3)](conjectures/solved/de-leo-cross-free-odd-tori/) | ✅ |
| [De Leo · Formal homotopy classes on Tⁿ (all n ≥ 3)](conjectures/solved/de-leo-formal-homotopy-classes/) | ✅ | [Gromov 59 · Polynomial and entire weighted powers (p ≥ 3)](conjectures/solved/gromov-59-weighted-differential-powers/PROOF.md) | ✅ |
| [Gromov 44 · Smooth and analytic minimum on the plane](conjectures/solved/gromov-44-minimum-power-width/PROOF.md) | ✅ | [Gromov 77 · Infinitesimal inversion for Euclidean targets](conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md#euclidean-specialization-and-item-77) | ✅ |
| [Gromov 42 · Infinitesimal inversion of metric induction](conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md) & [2023 generic invertibility prediction](conjectures/solved/gromov-42-infinitesimal-inversion/PROOF.md#generic-immersions) | ✅ | [Kružík–Riva 2.1 · Membrane pressure](conjectures/solved/kruzik-riva-membrane-pressure/PROOF.md) | ✅ |
| [Gromov 3.A · Controlled curvatures (subfreedom disproved)](conjectures/solved/gromov-3a-controlled-curvature/PROOF.md) | ✅ | [Blackstone–Miller–Mitchell 1.9–1.10 · Pearcey integral](conjectures/solved/pearcey-benjamin-ono-string-equation/PROOF.md) | ✅ |
| [Chatterjee 5.1 · 4D SU(2) radial-limit refutation](yang-mills/lean/MassGap/PlaquetteDecay/) | ✅ | [Buoso–Freitas · Clamped rectangles](conjectures/solved/clamped-plate-rectangles/PROOF.md) | ✅ |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| [Yang–Mills](yang-mills/README.md) · [4D SU(2) lattice gap, uniform in the volume, for β ≤ 0.6](yang-mills/proofs/square-gap/) | ✅ | [Einstein shrinking-ball cost & Borsuk–Ulam obstruction](frameworks/constraints/) | ✅ |
| [Formal-adjoint multiplier skip & Nash–Moser engine](frameworks/methods/) | ✅ | [SU(2) · Wilson Gram bounds](yang-mills/proofs/wilson-gram/PROOF.md) | ✅ |
| [SU(2) · Plaquette cutoff dimension](yang-mills/proofs/electric-packets/PROOF.md) | ✅ | [SU(2) · Vacuum cost of spatial blocking](yang-mills/proofs/vacuum-blocking/PROOF.md) | ✅ |
| [SU(N) · Single-link energy bounds](yang-mills/proofs/link-energy/PROOF.md) | ✅ | [SU(N) · Strong-coupling plaquette variance](yang-mills/proofs/plaquette-variance/PROOF.md) | ✅ |
| [SU(N) · Periodic physical vacuum](yang-mills/proofs/physical-vacuum/PROOF.md) | ✅ | [Fusion · Magnetic control of local heat deposition](fusion/) | ✅ |

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [yang-mills/statement/clay-statement](yang-mills/statement/clay-statement/) retain their original `LICENSE` and `NOTICE`.

If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized proofs), please credit **Adam Betka** ([adambetka.com](https://adambetka.com/) · [X @lowgmath](https://x.com/lowgmath)) and cite via [CITATION.cff](CITATION.cff) (or GitHub's **Cite this repository**).
