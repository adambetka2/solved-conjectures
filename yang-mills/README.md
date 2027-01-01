# Yang–Mills

The [Clay statement](statement/clay-statement/README.md) specifies the continuum problem. The [lattice results](proofs/) and the [continuum adapters](lean/Wightman/) leave that problem open.

| Topic | Sources |
|---|---|
| Uniform lattice estimates | [Square gap](proofs/square-gap/PROOF.md) · [Cube gap](proofs/cube-gap/PROOF.md) · [Wilson Gram bounds](proofs/wilson-gram/PROOF.md) |
| Vacuum and transfer | [Physical vacuum](proofs/physical-vacuum/PROOF.md) · [Trial trace](docs/trial_trace.md) · [Tail](analysis/Tail.lean) · [Transport](analysis/Transport.lean) |
| Local estimates | [Single-link energy](proofs/link-energy/PROOF.md) · [Blocking](proofs/vacuum-blocking/PROOF.md) · [Plaquette variance](proofs/plaquette-variance/PROOF.md) |
| Quantum rigidity | [Quantum library](quantum/README.md) · [Mass gap library](lean/MassGap/) |
| Spin and response estimates | [Joint theorems and verification](lean/Joint/PROOF.md) · [YMSpin](lean/Joint/YMSpin/) · [QuantitativeRFLean](lean/Joint/QuantitativeRFLean/) |

From the repository root, `lake build YMMassGap Quantum VacuumAnalysis` builds the main libraries. Run `sh scripts/verify.sh joint` for the six joint modules. The [Wightman](../scripts/wightman.sh) and [continuum](../scripts/openai_continuum.sh) checks use [local Wilson sources](statement/wilson/README.md) or accept a local upstream Lean directory. The Clay statement has its own [pinned build](statement/clay-statement/README.md#check).
