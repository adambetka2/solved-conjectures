# Arsie–Lorenzoni–Moro conjectures on integrable conservation laws

**Partial result.** The [locked statements](lean/ConservationLaws/Statement.lean) formulate the dispersive Arsie–Lorenzoni–Moro conjecture ([Buryak–Rossi, *IMRN* 2025, Conjecture 4.1](https://doi.org/10.1093/imrn/rnaf315)) and the viscous Arsie–Lorenzoni–Moro conjectures ([Arsie–Lorenzoni–Moro, *Proc. R. Soc. A* 2015, Conjectures 3.2 & 3.3](https://doi.org/10.1098/rspa.2014.0124)) for conservation-law deformations $\partial_{t_d} u = \partial_x P_d$ of the Riemann hierarchy over formal jet differential series $\widehat{\mathcal{A}}_u = \mathbb{K}[[u]][u_1, u_2, \ldots][[\varepsilon]]$.

The existence and classification conjectures remain open here. The following results concern formal transformations and normal forms over a field of characteristic zero.

- [`centralizer_unique`](lean/ConservationLaws/JetAlgebra.lean) gives uniqueness of a commuting current with prescribed dispersionless part under the stated normalization.
- [`isCommutingCubicPair_shiftedPair`](lean/ConservationLaws/TaylorShift.lean) transports a commuting cubic pair to the generic point. The shift preserves normal form and the quasilinear coefficients under substitution.
- [`exists_normalForm_conservationDeformation`](lean/ConservationLaws/MiuraNormalForm.lean) puts a conservation deformation in normal form by a conservation Miura transformation. The same file proves the inverse law and invariance of the quasilinear coefficients.

The missing step is to construct and classify the normalized commuting hierarchies for prescribed invariants. Normalizing a given deformation does not establish its existence for arbitrary data.

## Proposed uniqueness argument

The [symbol calculation](https://github.com/adambetka2/solved-conjectures/blob/91d2fa94bf56668e9fbcaabe76f610772bb8da01/conjectures/partial/arsie-lorenzoni-moro-conservation-laws/docs/statement.md#proof-strategy) proposes filtering discrepancies by excess weight. After the generic shift, the leading discrepancy should solve the linearized KdV or Burgers pair equation. The proposed descent sends $(F,G)$ to $(\partial_w F,\partial_w G-F)$. To conclude uniqueness one must still show that the derivative-only kernel vanishes under the normal-form constraints, including the low derivative lengths. If uniqueness holds in the dispersive case, replacing $\varepsilon$ by $-\varepsilon$ preserves the even invariants and forces parity.

Run `lake build ConservationLaws`. Import `ConservationLaws` and run `#print axioms ConservationLaws.exists_normalForm_conservationDeformation`.
