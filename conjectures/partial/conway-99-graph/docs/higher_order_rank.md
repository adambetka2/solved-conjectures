# Higher-order rank frameworks for the Conway 99 square space

## Status and scope

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) in its [unrestricted Mathlib form](../lean/Conway99/MathlibStatement.lean). For every finite simple graph $G$ satisfying `G.IsSRGWith 99 14 1 2` (with no automorphism, grid, or prism assumptions and no brute-force search), let $m := \dim_{\mathbb Q}(\mathrm{squareSpace}\; G)$ over $\mathbb Q$.

Existing local Lean bounds establish $288 \le m \le 750$ (via `edge_gap_bounds` and `CubeLoss`). Reaching the $m \le 400$–$550$ regime requires moving strictly beyond degree-4 trace/Frobenius bounds in the adjacency matrix $A$: on both the 243-vertex sister graphs (`srg(243, 22, 1, 2)`) and Conway 99 parameter counts, every pure degree-4 Cauchy–Schwarz test on $X_D$, $tX$, $R = \mathrm{Sym}(E \otimes F)$, or $D_+$ hits the degree-4 Halmos spectral wall (corresponding to $m \approx 703$–$750$ on Conway 99).

This work formalizes four rational, exact, higher-order operator frameworks in Lean 4 that bypass the degree-4 wall without assuming any extra graph structure:

1. **Harmonic and square-swap projector algebra** ([HarmonicProjector.lean](../lean/Conway99/HarmonicProjector.lean))
2. **Exact enlarged-subspace skew-commutator lifting and saturation** ([CommutatorLift.lean](../lean/Conway99/CommutatorLift.lean))
3. **Cubic contraction, cubic-remainder orthogonal block lower bounds, and degree-6/8 weighted polynomial residuals** ([CubicResidual.lean](../lean/Conway99/CubicResidual.lean))
4. **Exact $\tau$-cancellation, degree-4 cubic-sum lower bound, $H_M$ cubic reduction, and $+1$-eigenspace / complement-rank classification** ([TauCubicSplit.lean](../lean/Conway99/TauCubicSplit.lean))

This is a **partial structural and operator-theoretic result**: no new unconditional numerical upper bound below 750 on $m$ is claimed here. Every identity and inequality below is proved unconditionally over $\mathbb Q$ for every `G.IsSRGWith 99 14 1 2`.

---

## 1. Harmonic and square-swap projector algebra

Module: [`Conway99.HarmonicProjector`](../lean/Conway99/HarmonicProjector.lean).

Let $\mathrm{symmetrize}\; V$ denote orthogonal projection onto symmetric matrices `symSpace V`, and let $P_{\mathrm{Close}} = \mathrm{closeProjection}\; G$ project onto symmetric matrices supported on the diagonal and edges (`closeSpace G`). Define:

- `harmonicSpace G` $= \mathrm{positiveBlock}\; G \sqcup \mathrm{negativeBlock}\; G$, with orthogonal projector $Q_H = \mathrm{harmonicProjection}\; G = E(\cdot)E + F(\cdot)F$ on symmetric matrices.
- `symCrossProjection G` ($Q_R$) $= \mathrm{crossProjection}\; G \circ \mathrm{symmetrize}\; V = E(\cdot)F + F(\cdot)E$ on symmetric matrices.
- `nonedgeProjection G` ($N$) $= \mathrm{symmetrize}\; V - P_{\mathrm{Close}}$.
- `evenSignProjection G` ($P_{D_+}$) $= N - P$, where $P = \mathrm{signProjection}\; G$, and `evenSigns G` $= \mathrm{range}(P_{D_+})$.
- `squareSwap G` ($\tau$) $= P_{D_+} - P$, satisfying $\tau^2 = N$, $P = \tfrac{1}{2}(N - \tau)$, and $P_{D_+} = \tfrac{1}{2}(N + \tau)$.
- `centeredSym V` $= \mathrm{symSpace}\; V \sqcap \ker(\mathrm{loads}\; V)$ and `centeredSigns G` ($D_0$) $= \mathrm{signs}\; G \sqcap \ker(\mathrm{loads}\; V)$.

Key verified results:
- `centered_signs_ker_harmonic`: $D_0 \sqcap \ker(Q_H) = \mathrm{squareSpace}\; G$.
- `centered_signs_dim`: $\dim_{\mathbb Q}(D_0) = 1981$.

---

## 2. Skew-commutator lifting and exact saturation

Module: [`Conway99.CommutatorLift`](../lean/Conway99/CommutatorLift.lean).

Let `centeredSkew V` $= \{ Z \in M_{V \times V}(\mathbb Q) \mid Z^T = -Z \land \mathrm{loads}\; V\; Z = 0 \}$.

Key verified results:
- `exists_orth_proj`: every subspace $W \le M_{V \times V}(\mathbb Q)$ admits a self-adjoint rational orthogonal projection $P_W$ (via `LinearMap.BilinForm.exists_orthogonal_basis` on `entryPair`).
- `mixed_eq_commutator_centeredSkew`: $\mathrm{commutator}\; G(\mathrm{centeredSkew}\; V) = \mathrm{mixed}\; G$.
- `double_commutator_eq_cross`: for every $X \in \mathrm{centeredSym}\; V$, $[A, [A, X]] = 49 \cdot Q_R X$.
- `commutator_lift_kernel_dim`: for every subspace $U$ with $D_0 \sqcap U = \bot$ and $U \le D_0 \sqcup \mathrm{mixed}\; G$,
  $$\dim_{\mathbb Q}\bigl((D_0 \sqcup U) \sqcap \mathrm{mixed}\; G\bigr) = m + \dim_{\mathbb Q}(U).$$
- `commutator_lift_rank_invariance`: if additionally $U \le \mathrm{centeredSym}\; V$ and $P_W$ is the orthogonal projection onto $W = D_0 \sqcup U$, then
  $$\mathrm{rank}(P_W Q_H P_W) + m = 1981.$$
- `commutator_lift_from_skew`: for any $S \le \mathrm{centeredSkew}\; V$ and any projection $P_{D_0}$ onto $D_0$, setting $U = (I - P_{D_0})([A, S])$ and $W = D_0 \sqcup U$ preserves $\mathrm{rank}(P_W Q_H P_W) + m = 1981$.
- `commutator_lift_exact_saturation`: taking $S_{\mathrm{sat}} = [A, D_0]$ and $W_{\mathrm{sat}} = D_0 \sqcup (I - P_{D_0})([A, S_{\mathrm{sat}}])$, the compressed operator $T = P_{W_{\mathrm{sat}}} Q_H P_{W_{\mathrm{sat}}}$ is an exact orthogonal projection ($T^2 = T$) with zero Halmos gap:
  $$\operatorname{tr}(T) + m = 1981, \qquad \operatorname{tr}(T^2) + m = 1981.$$

---

## 3. Cubic contraction, cubic-remainder block bounds, and weighted polynomial residuals

Module: [`Conway99.CubicResidual`](../lean/Conway99/CubicResidual.lean).

Key verified results:
- `cubic_contraction_rank`: for any self-adjoint idempotents $P_W, Q$ and $T = P_W Q P_W$,
  $$\bigl(\operatorname{tr}(T) - \operatorname{tr}(T^2)\bigr)^2 \le \bigl(\operatorname{tr}(T^2) - \operatorname{tr}(T^3)\bigr)\bigl(\mathrm{rank}(T) - \operatorname{tr}(T)\bigr).$$
  The proof is purely rational via $\mathrm{entryNorm}((I - Q)(P_R - c T)) \ge 0$ for all $c \in \mathbb Q$.
- `cubic_remainder_norm`: for any self-adjoint idempotent $P_W$ with image in `centeredSym V` and $T = P_W Q_H P_W$,
  $$\operatorname{tr}(T) - 2\operatorname{tr}(T^2) + \operatorname{tr}(T^3) = \mathrm{entryNorm}\bigl((I - P_W) Q_H P_W Q_R\bigr).$$
- `cubic_remainder_block_lower`: for any self-adjoint idempotent $P_Z$ with $P_W P_Z = 0$,
  $$\bigl(\operatorname{tr}(P_Z Q_H P_W Q_H)\bigr)^2 \le \operatorname{tr}(P_Z Q_R) \cdot \mathrm{entryNorm}(P_Z Q_H P_W Q_R).$$
- `cubic_remainder_family_lower`: for any finite pairwise-orthogonal family $\{P_{Z_i}\}_{i \in s}$ of self-adjoint idempotents orthogonal to $P_W$,
  $$\sum_{i \in s} \mathrm{entryNorm}(P_{Z_i} Q_H P_W Q_R) \le \operatorname{tr}(T) - 2\operatorname{tr}(T^2) + \operatorname{tr}(T^3).$$
  Combining this with `cubic_remainder_block_lower` and `cubic_contraction_rank` yields a strictly-stronger-than-Cauchy–Schwarz lower bound on $\mathrm{rank}(T)$ using only degree-4 traces on the orthogonal complement of $W$.
- `weighted_polynomial_rank`, `conway_weighted_polynomial_rank`, and `conway_independent_residual_rank`: formalizes the full degree-6/8 weighted polynomial residual inequality of [rank_residual.md](rank_residual.md) for $K = \mathrm{jointMove}\; G\; f\; g\; l$, $S = \mathrm{thinSource}\; G$, $W = I + t S S^*$ ($t \ge 0$), and both $V = a K - b K W K$ and the independent-coefficient form $V = a K - b K^2 - d (K S)(K S)^*$:
  $$2a\mu_1 - (a^2 + 2b)\mu_2 + 2ab\mu_3 - b^2\mu_4 \le 2079 - m, \qquad \mu_j := \operatorname{tr}((K W)^j),$$
  and
  $$2\operatorname{tr}(V W) - \operatorname{tr}((V W)^2) \le 2079 - m.$$

---

## 4. Exact $\tau$-cancellation, degree-4 cubic-sum bound, and $H_M$ spectral classification

Module: [`Conway99.TauCubicSplit`](../lean/Conway99/TauCubicSplit.lean).

Put $X_D = P Q_H P$, $Y_+ = P_{D_+} Q_H P_{D_+}$, $B = Q_H N Q_H$, $A_{\mathrm{op}} = Q_H \tau Q_H$, $C = P_{\mathrm{Close}} Q_H P_{\mathrm{Close}}$, $S = \mathrm{harmonicReflection}\; G = 2 Q_H - \mathrm{symmetrize}\; V$, and $H_M = \mathrm{swapReflectionAvg}\; G = \tfrac{1}{2}(\tau S + S \tau)$.

Key verified results:
- `tau_cubic_sum`: all odd powers of $\tau$ cancel in the cubic sum,
  $$\operatorname{tr}(X_D^3) + \operatorname{tr}(Y_+^3) = \tfrac{1}{4}\operatorname{tr}(B^3) + \tfrac{3}{4}\operatorname{tr}(A_{\mathrm{op}} B A_{\mathrm{op}}).$$
- `tau_cubic_diff`:
  $$\operatorname{tr}(Y_+^3) - \operatorname{tr}(X_D^3) = \tfrac{3}{4}\operatorname{tr}(B^2 A_{\mathrm{op}}) + \tfrac{1}{4}\operatorname{tr}(A_{\mathrm{op}}^3).$$
- `tau_cubic_orth_extension` and `tau_cubic_thin`: exact cubic expansion for any orthogonal idempotent extension $P_W = P + P_{\mathrm{Th}}$ (in particular $P_{\mathrm{Th}} = \mathrm{thinProjection}\; G$) with $B_{\mathrm{th}} = Q_H (N + 2 P_{\mathrm{Th}}) Q_H$:
  $$\operatorname{tr}(T^3) = \tfrac{1}{8}\bigl(\operatorname{tr}(B_{\mathrm{th}}^3) - 3\operatorname{tr}(B_{\mathrm{th}}^2 A_{\mathrm{op}}) + 3\operatorname{tr}(A_{\mathrm{op}} B_{\mathrm{th}} A_{\mathrm{op}}) - \operatorname{tr}(A_{\mathrm{op}}^3)\bigr).$$
- `tau_aba_defect`, `tau_aba_lower`, `tau_b_cubic_lower`, and `tau_sum_degree4_lower`:
  $$\operatorname{tr}(A_{\mathrm{op}} B A_{\mathrm{op}}) = \operatorname{tr}(A_{\mathrm{op}}^2) - \mathrm{entryNorm}(P_{\mathrm{Close}} A_{\mathrm{op}}) \ge \operatorname{tr}(A_{\mathrm{op}}^2) - \bigl(\operatorname{tr}(C) - \operatorname{tr}(C^2)\bigr),$$
  $$\bigl(\operatorname{tr}(B^2)\bigr)^2 \le \operatorname{tr}(B)\operatorname{tr}(B^3),$$
  yielding the pure degree-4 lower bound on the degree-6 sum $\operatorname{tr}(X_D^3) + \operatorname{tr}(Y_+^3)$:
  $$\bigl(\operatorname{tr}(B^2)\bigr)^2 + 3\operatorname{tr}(B)\bigl(\operatorname{tr}(A_{\mathrm{op}}^2) - (\operatorname{tr}(C) - \operatorname{tr}(C^2))\bigr) \le 4\operatorname{tr}(B)\bigl(\operatorname{tr}(X_D^3) + \operatorname{tr}(Y_+^3)\bigr).$$
- `swap_trace_zero`, `hm_comm_harmonic`, and `hm_cubic_identity`: $\operatorname{tr}(\tau) = 0$, $Q_H H_M = H_M Q_H = A_{\mathrm{op}}$, and the cubic term $\operatorname{tr}(A_{\mathrm{op}}^3)$ isolates cleanly into $H_M^3$ plus a single degree-4 term:
  $$\operatorname{tr}(A_{\mathrm{op}}^3) = \tfrac{1}{2}\operatorname{tr}(H_M^3) + \tfrac{3}{8}\operatorname{tr}(N S \tau S).$$
- `signs_ker_harmonic`: strengthening `centered_signs_ker_harmonic` to the full space `signs G`,
  $$\mathrm{signs}\; G \sqcap \ker(Q_H) = \mathrm{squareSpace}\; G$$
  (proved by showing the diagonal of $\mathrm{shift}\; G\; X$ forces $(A + 15 I)(\mathrm{loads}\; V\; X) = 0$, whose eigenvalues $29, 18, 11$ are all nonzero).
- `evenSigns_inter_harmonic`: $\mathrm{evenSigns}\; G \sqcap \mathrm{harmonicSpace}\; G = \mathrm{centeredDual}\; G$.
- `hm_complement_identity`:
  $$\mathrm{symmetrize}\; V - H_M = \tfrac{1}{2}\bigl((S - \tau)^2 + P_{\mathrm{Close}}\bigr).$$
- `hm_plus_one_eigenspace` and `hm_plus_one_dim`:
  $$\mathrm{symSpace}\; V \sqcap \ker(H_M - I) = \mathrm{centeredDual}\; G \sqcup \mathrm{squareSpace}\; G,$$
  $$\dim_{\mathbb Q}\bigl(\mathrm{symSpace}\; V \sqcap \ker(H_M - I)\bigr) = 2m + 66.$$
- `hm_complement_rank` and `hm_residual_bound`:
  $$\mathrm{rank}(\mathrm{symmetrize}\; V - H_M) + 2m = 4884,$$
  and for every endomorphism $K$, setting $V_{\mathrm{op}} = (\mathrm{symmetrize}\; V - H_M) \circ K$,
  $$\bigl(\operatorname{tr}(V_{\mathrm{op}})\bigr)^2 \le (4884 - 2m)\,\mathrm{entryNorm}(V_{\mathrm{op}}).$$

---

## Remaining gap to $m \le 400$

All four modules isolate the exact degree-6 bottleneck:
- In `cubic_contraction_rank` + `tau_cubic_thin` + `hm_cubic_identity`, breaking past $m \approx 700$ into the $m \approx 400$–$550$ range reduces to establishing an explicit combinatorial upper bound on the single degree-6 trace $\operatorname{tr}(H_M^3)$ (equivalently $\operatorname{tr}(A_{\mathrm{op}}^3)$) or an explicit lower bound on $2a\mu_3 - b\mu_4$ in `conway_weighted_polynomial_rank` (or an explicit low-degree subspace $S \le \mathrm{centeredSkew}\; V$ in `commutator_lift_from_skew` whose Gram matrix can be controlled analytically).

---

## Verification

Build all four modules and check with `-DwarningAsError=true`:

```sh
lake build +Conway99.HarmonicProjector +Conway99.CommutatorLift +Conway99.CubicResidual +Conway99.TauCubicSplit
for f in HarmonicProjector CommutatorLift CubicResidual TauCubicSplit; do
  lake env lean -DwarningAsError=true "conjectures/partial/conway-99-graph/lean/Conway99/${f}.lean"
done
```

All 34 main declarations across the four modules use only `[propext, Classical.choice, Quot.sound]` and passed independent paranoid kernel verification via `leanexport` and `leanchecker-paranoid --from-export`:

```sh
roots=(
  centered_signs_ker_harmonic centered_signs_dim
  exists_orth_proj mixed_eq_commutator_centeredSkew double_commutator_eq_cross
  commutator_lift_kernel_dim commutator_lift_rank_invariance
  commutator_lift_from_skew commutator_lift_exact_saturation
  cubic_contraction_rank cubic_remainder_norm cubic_remainder_block_lower
  cubic_remainder_family_lower weighted_polynomial_rank
  conway_weighted_polynomial_rank conway_independent_residual_rank
  tau_cubic_sum tau_cubic_diff tau_cubic_orth_extension tau_cubic_thin
  tau_aba_defect tau_aba_lower tau_b_cubic_lower tau_sum_degree4_lower
  swap_trace_zero hm_comm_harmonic hm_cubic_identity
  signs_ker_harmonic evenSigns_inter_harmonic hm_complement_identity
  hm_plus_one_eigenspace hm_plus_one_dim hm_complement_rank hm_residual_bound
)
export_path=$(mktemp)
lake env leanexport Conway99.TauCubicSplit -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
rm -f "$export_path"
```
