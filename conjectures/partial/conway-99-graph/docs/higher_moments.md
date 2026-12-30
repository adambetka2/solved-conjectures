# Higher moments and thin Schur deflation

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean) unchanged. Every theorem below applies to every finite simple graph with Mathlib parameters $99,14,1,2$, with no automorphism, grid, or prism assumption.

Let $m=\dim_{\mathbb Q}\mathrm{squareSpace}(G)$ and $k=\dim_{\mathbb Q}\mathrm{edgeKernel}(G)\le 10$ ([`edge_ten`](../lean/Conway99/EdgeGap.lean)). The unconditional interval on `main` is $288\le m\le 766$ ([`edge_gap_bounds`](../lean/Conway99/EdgeGap.lean) and [`star_upper`](../lean/Conway99/StarRank.lean)). The goal was to develop analytic methods capable of a large reduction toward $m\approx 400$ (and $300$), rather than incremental refinements near $760$, and to examine the lower bound toward $330$. **No unconditional upper bound below 766 and no unconditional lower bound above 288 are proved here.** Instead, we formalize in Lean the rational higher-moment and Schur-deflation framework, exact structural identities on centered sign matrices and thin edge matrices, the algebraic barrier for degree-2 thin tests, and exact conditional thresholds down to $m\le 394$, and we isolate the exact 6-step analytic obstructions that block an unconditional jump to the $400$–$550$ range.

## Rational higher-moment and Schur-complement engine

All statements are in `Conway99.Correspondence`. Let $\langle X,Y\rangle=\sum_{i,j}X_{ij}Y_{ij}$ (`entryPair`) on $\mathrm{Matrix}\,V\,V\,\mathbb Q$, with adjoint `dualMap` and trace $\operatorname{tr}$ over $\mathrm{Matrix}\,V\,V\,\mathbb Q$.

In [HigherMoments.lean](../lean/Conway99/HigherMoments.lean), for any self-adjoint endomorphism $K$ (`dualMap K = K`), using an orthogonal basis for `entryPair` on $\operatorname{range} K$ (without spectral factorization over $\mathbb R$):

| Theorem | Hypothesis on $K$ | Rational lower bound on $\operatorname{rank} K$ |
| --- | --- | --- |
| `quad_rank_bound` | `dualMap K = K` | $z^{-2}\big(2z\operatorname{tr}K-\operatorname{tr}K^2\big)$ |
| `cubic_rank_bound` | `dualMap K = K`, $K\le I$ | $(1+2a)\operatorname{tr}K-(a^2+2a)\operatorname{tr}K^2+a^2\operatorname{tr}K^3$ |
| `quartic_rank_bound` | `dualMap K = K` | $2a\operatorname{tr}K-(a^2-2b)\operatorname{tr}K^2-2ab\operatorname{tr}K^3-b^2\operatorname{tr}K^4$ |
| `quintic_rank_bound` | `dualMap K = K`, $K\le I$ | $(1+2a)\operatorname{tr}K-(a^2+2a-2b)\operatorname{tr}K^2-(2ab-a^2+2b)\operatorname{tr}K^3-(b^2-2ab)\operatorname{tr}K^4+b^2\operatorname{tr}K^5$ |
| `sextic_rank_bound` | `dualMap K = K` | $2a\operatorname{tr}K-(a^2-2b)\operatorname{tr}K^2-(2ab-2c)\operatorname{tr}K^3-(b^2+2ac)\operatorname{tr}K^4-2bc\operatorname{tr}K^5-c^2\operatorname{tr}K^6$ |

For a self-adjoint positive semidefinite $K$ and any subspace $U$ on which $K$ is strictly positive (`∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)`), the rational Schur complement $S=K-KP_U^K$ (`schurComplement`) is defined via a $K$-orthogonal rational basis of $U$. It is self-adjoint (`schur_dual`), satisfies $0\le S\le K$ (`schur_nonneg`, `schur_le`), has $\ker S=\ker K\oplus U$ (`schur_ker`), and satisfies exact rank deflation (`schur_rank_eq`):
$$
\operatorname{rank}K=\dim U+\operatorname{rank}S.
$$
The theorems `schur_quad_bound`, `schur_cubic_bound` and `schur_quartic_bound` combine exact deflation with the degree-$2,3,4$ moment bounds on $S$.

## Normalized square operator and centered identities

Let $A$ be the adjacency matrix, $L(X)=AX+XA+X$ (`shift`), $P$ the sign projection (`signProjection`), $\ell(X)=X\mathbf 1$ (`loads`), and $M$ the edge-symmetrizing projection (`edgeHalf`).

In [SquareOperator.lean](../lean/Conway99/SquareOperator.lean), the 98-dimensional vertex-potential layer inside `signs G` has exact orthogonal projection
$$
V_\ell = B\circ\Bigl(-\tfrac1{44}E-\tfrac1{135}F\Bigr)\circ\ell\circ P
$$
(`vertexLayer`), where $E=\mathrm{projE}\,G$ and $F=\mathrm{projF}\,G$. Subtracting it gives the orthogonal projection $P_0=P-V_\ell$ (`centeredSignProj`) onto `centeredSigns G` $= \mathrm{signs}\,G\cap\ker\ell$, with exact dimension (`centeredSigns_dimension`):
$$
\dim_{\mathbb Q}(\mathrm{centeredSigns}\,G)=1981.
$$
The normalized operator $K_0=\frac1{49}P_0 L^2 P_0$ (`squareOperator`) is self-adjoint (`squareOp_dual`), satisfies $0\le K_0\le I$ (`squareOp_nonneg`, `squareOp_le_one`, via `shift_bound` in [RankEnergy.lean](../lean/Conway99/RankEnergy.lean)), has kernel inside `centeredSigns G` equal to `squareSpace G` (`squareOp_ker_eq`), and gives the exact rank identity (`squareOp_rank`):
$$
\operatorname{rank}K_0 + m = 1981.
$$
Applying `HigherMoments` yields `squareOp_quad_upper`, `squareOp_cubic_upper` and `squareOp_quartic_upper`.

Three exact structural identities are proved unconditionally in [SquareOperator.lean](../lean/Conway99/SquareOperator.lean):

* `centered_sandwich_square`: for every symmetric $X$ with $\ell(X)=0$,
  $$
  \langle X,AXA\rangle = -\tfrac{97}{8}\langle X,X\rangle + \tfrac{1}{2}\Bigl\|AX+XA+\tfrac{1}{2}X\Bigr\|_F^2.
  $$
* `centered_shift_square` and `squareOp_quadratic_form`: for every symmetric $X$ with $\ell(X)=0$,
  $$
  \|LX\|_F^2 = 24\|X\|_F^2 + \langle X,LX\rangle + 2\langle X,AXA\rangle,
  $$
  so $49\langle X,K_0 X\rangle = 24\|X\|_F^2 + \langle X,LX\rangle + 2\langle X,AXA\rangle$ on `centeredSigns G`.
* `edge_shift_opposed_zero` and `edge_shift_reflection`: $M(LX)=0$ for every $X\in\mathrm{signs}\,G$, hence $M(L(Y-2PY))=M(LY)$ for every matrix $Y$.

## Thin sandwich factorization and exact Schur deflation

Let $\Theta$ be the thin projection (`thinProjection`, range `thinSpace G` of dimension $364$ by `thinSpace_dimension`), $O$ the opposite-edge operator (`opposite`), and $S_t=\partial\circ\mathrm{edgeSection}\circ\Theta$ (`thinSource`). In [ThinSchur.lean](../lean/Conway99/ThinSchur.lean), for every thin matrix $B$ (`Thin G B`):

* `thin_sandwich_diag`: $(ABA)_{ii}=0$ for every vertex $i$.
* `thin_sandwich_edge`: $M(ABA)=OB-B$.
* `thin_shift_energy`: $\|LB\|_F^2 = 22\|B\|_F^2 + 2\langle B,OB\rangle$.
* `thin_sandwich_norm`: $\|ABA\|_F^2 = 155\|B\|_F^2 + \langle B,OB\rangle$.
* `thin_nonedge_norm`: $\|ABA-M(ABA)\|_F^2 = 154\|B\|_F^2 + 3\langle B,OB\rangle - \|OB\|_F^2$.
* `thin_sign_sandwich_bound` and `thin_operator_factorization`:
  $$
  \|P(ABA)\|_F^2 \le 154\|B\|_F^2 + 3\langle B,OB\rangle - \|OB\|_F^2 \le \langle B,(11\Theta+\Theta O\Theta)(14\Theta-\Theta O\Theta)B\rangle.
  $$

On `thinSpace G`, $S_t B$ lies in `centeredSigns G` and satisfies $L(S_t B)=-LB$, giving (`thinSource_energy`, `thinSource_energy_opposite`)
$$
\langle S_t B, K_0(S_t B)\rangle = \tfrac1{49}\|LB\|_F^2 = \tfrac2{49}\bigl(11\|B\|_F^2+\langle B,OB\rangle\bigr).
$$
Choosing a complement of `edgeKernel G` inside `thinSpace G` and mapping by $S_t$ produces `thinPositive G`, on which $K_0$ is strictly positive (`thinPositive_pos`), with exact dimension (`thinPositive_dim`)
$$
\dim_{\mathbb Q}(\mathrm{thinPositive}\,G)+k=364.
$$
Its Schur complement $S_{\mathrm{Th}}=\mathrm{thinSchur}\,h$ satisfies (`thinSchur_rank`, `thinSchur_rank_le`)
$$
\operatorname{rank}S_{\mathrm{Th}} + m + 364 = 1981 + k,\qquad \operatorname{rank}S_{\mathrm{Th}} + m \le 1627,
$$
together with unconditional parametric inequalities `thinSchur_quad_upper`, `thinSchur_cubic_upper`, `thinSchur_quartic_upper` and `thinSchur_quintic_upper`.

## Conditional thresholds and the degree-2 barrier

In [ThinSchur.lean](../lean/Conway99/ThinSchur.lean), four conditional threshold theorems record explicit rational trace targets on $S_{\mathrm{Th}}$ (all four moment tuples satisfy the $[0,1]$ Hankel realizability conditions and match the Golay243 Schur moment ratios $s_2/s_1\approx 0.765$, $s_3/s_2\approx 0.837$, $s_4/s_3\approx 0.878$):

| Theorem | Rational moment hypotheses on $S_{\mathrm{Th}}$ | Polynomial parameters | Implied bound |
| --- | --- | --- | --- |
| `schur_target_617` | $\operatorname{tr}S_{\mathrm{Th}}\ge 769$, $\operatorname{tr}S_{\mathrm{Th}}^2\le 586$ | $z=\tfrac{19}{25}$ | $m\le 617$ |
| `cubic_target_493` | $\operatorname{tr}S_{\mathrm{Th}}\ge 770$, $\operatorname{tr}S_{\mathrm{Th}}^2\le 586$, $\operatorname{tr}S_{\mathrm{Th}}^3\ge 493$ | $a=2$ | $m\le 493$ |
| `quartic_target_426` | same, plus $\operatorname{tr}S_{\mathrm{Th}}^4\le 435$ | $a=\tfrac{39}{10},b=-\tfrac{31}{10}$ | $m\le 426$ |
| `quartic_target_394` | same, plus $\operatorname{tr}S_{\mathrm{Th}}^4\le 432$ | $a=\tfrac{43}{10},b=-\tfrac{18}{5}$ | $m\le 394$ |

By contrast, `quad_bound_ceiling` and `degree2_thin_barrier` prove that for every $z\in\mathbb Q$,
$$
2z(875-105)-\Bigl(658-\tfrac{105^2}{354}\Bigr)\le z^2(1627-681).
$$
Thus, even assuming the ideal trace loss $a=105$ on the $354$ thin modes and zero prism/cube excess ($\operatorname{tr}K_0\le 875$, $\operatorname{tr}K_0^2\ge 658$), a degree-2 test that drops the off-diagonal coupling $2\|P_1 K_0(I-P_1)\|_F^2$ cannot prove $m\le 680$.

## Experimental benchmarks and exact obstructions (outside Lean)

The numerical tables below are floating-point experiments outside Lean on the realized $\mathrm{srg}(v,k,1,2)$ graphs $K_3\square K_3$ ($v=9$) and the Berlekamp–van Lint–Seidel / Golay graph (`Golay243`, $v=243$, $k=22$, $\dim D_0=13123$, true $m=2640$, `StarRank` analog $4603$), together with the exact Conway 99 trace budget ($\dim D_0=1981$, $\operatorname{tr}K_0\in[874.71,874.94]$, $\operatorname{tr}K_0^2\in[658.16,677.17]$). They are not theorems.

1. **Degree-2 and alternative 4-step operators do not reach $400$–$550$.** On `Golay243` (true $m=2640$, `StarRank` $=4603$):
   * pure degree-2 on $K_0$: $5202$ (Conway 99: $818$–$851$);
   * dual weighted operator $\widetilde K(w)$ on $W_0=E\otimes_{\mathrm{sym}}F$ using all 9 orthogonal projections (`Diag`, `Tri`, `Star`, `Thin`, `Deq`): $5278$ (with `Thin O Thin`: $5270$; with all edge/thin $A\cdot A$ couplings excluding `Deq_A.A_Deq`: $4995$);
   * restricted operator $K_{R_f}=P_{R_f}P_{D_=}P_{R_f}$: $4966$;
   * no-inverse Frobenius witnesses $\{K_0, S_1 S_1^* K_0, K_0 S_1 S_1^* K_0\}$: $5021$;
   * degree-4/6 in the 1-step operator $U=T|_{D_{\mathrm{bal}}}$: $5593$–$5756$;
   * exact thin Schur deflation dropping off-diagonal coupling ($a=422.07$, $r_1=1540$): $4550$ (Conway 99 with $a\approx 105.3$: $697$, hard ceiling $681$; with LP over $(\lambda_i,g_i)$ using `thin_operator_factorization`: $725$–$764$).

2. **Exact Schur and higher moments reach $400$–$617$, but every path hits a 6-step obstruction.** On `Golay243`:
   * exact thin Schur (keeping $2\|P_1 K_0(I-P_1)\|_F^2 = 202.4$): degree-2 gives $4206$ (Conway 99 target: $\le 617$);
   * degree-3 on $S_{\mathrm{Th}}$: $3454$ (Conway 99 target: $\le 493$);
   * degree-4 on $S_{\mathrm{Th}}$: $3135$ (Conway 99 target: $\le 426$ / $\le 394$).

   Three specific 6-step missing implications block an unconditional proof of these inputs on Conway 99:

   * **Missing step 1 (controlling $P_=(ABA)$ on thin matrices).** `thin_operator_factorization` bounds $\|P(ABA)\|_F^2 + \|P_=(ABA)\|_F^2$ together, giving only $a\le 210.55$ without a lower bound on $\|P_=(ABA)\|_F^2$. Reaching $a\le 105.3$ requires lower-bounding the equal-diagonal nonedge part $\|P_=(ABA)\|_F^2$ (about half of $\|ABA-M(ABA)\|_F^2$).
   * **Missing step 2 (lower-bounding the off-diagonal Schur coupling $2\|P_1 K_0(I-P_1)\|_F^2$).** This equals $\operatorname{tr}(P_1 K_0^2)-\operatorname{tr}((P_1 K_0 P_1)^2)$ and depends on the 6-step operator $S_t^* K_0^3 S_t = \frac{4}{49^3}\|L(P_0(ABA))\|_F^2$ on `Thin`. Testing against $L(B)$ recovers only the Cauchy–Schwarz floor ($48.5\%$ on `Golay243`), and all tested $J_{\mathrm{opp}}$-free linear witnesses recover only $52.9\%$ ($+4.4\%$ above the floor).
   * **Missing step 3 (lower-bounding the 6-step cubic remainder $T_3$).** Expanding $\operatorname{tr}(Z^3)$ separates into 4-step terms $T_1+T_2$ plus the 6-step term $T_3$, which `centered_sandwich_square` expresses via $\|A(JM_0)+(JM_0)A+\frac12(JM_0)\|_F^2/32$. Using `edge_shift_reflection` to project onto edges and $Q_{\mathrm{non}}$ captures $76.9\%$ of this norm on $K_3\square K_3$ and $51.6\%$ on Gewirtz, but only $21.1\%$ on `Golay243`, leaving roughly $60\%$ of the energy in the outer nonedge block where non-cancellation between opposite-sign 4-cycles requires 6-cycle / 3-square control.

3. **Lower bound $288\le m$ toward $330$.** By [SquareValue.lean](../lean/Conway99/SquareValue.lean), $m=298+p-k$ (`period_rank`) and $m\ge 299$ implies $p\ge 1$ (`square_above_periods`), so no improvement on $k\le 10$ alone can raise the lower bound past $298$. Optimizing the `EdgeGap` polynomial over the full word algebra moves the upper bound on $k$ only from $10.9206$ to $10.9097$; proving $k\le 9$ ($m\ge 289$) would require reducing the 4-cycle count bound on the parallel graph below $700{,}000$ (currently $798{,}336$). Moreover, $m\ge 330$ is incompatible with the target $m\le 300$.

## Verification

Run `lake build +Conway99.ThinSchur` from the repository root. All 42 declarations listed in [Audit.lean](../lean/Conway99/Audit.lean) from [HigherMoments.lean](../lean/Conway99/HigherMoments.lean), [SquareOperator.lean](../lean/Conway99/SquareOperator.lean) and [ThinSchur.lean](../lean/Conway99/ThinSchur.lean) depend only on `propext`, `Classical.choice` and `Quot.sound`, and their joint export passed `leanchecker-paranoid --from-export`:

```sh
roots=(
  quad_rank_bound quad_bound_ceiling cubic_rank_bound quartic_rank_bound quintic_rank_bound sextic_rank_bound
  schur_rank_eq schur_quad_bound schur_cubic_bound schur_quartic_bound
  centeredSigns_dimension squareOp_rank centered_sandwich_square centered_shift_square
  edge_shift_opposed_zero edge_shift_reflection squareOp_quadratic_form
  squareOp_quad_upper squareOp_cubic_upper squareOp_quartic_upper
  thin_sandwich_diag thin_sandwich_edge thin_shift_energy thin_sandwich_norm
  thin_nonedge_norm thin_sign_sandwich_bound thin_operator_factorization
  thinSpace_dimension thinSource_energy thinSource_energy_opposite thinPositive_dim
  thinSchur_rank thinSchur_rank_le thinSchur_quad_upper thinSchur_cubic_upper
  thinSchur_quartic_upper thinSchur_quintic_upper
  schur_target_617 cubic_target_493 quartic_target_426 quartic_target_394 degree2_thin_barrier
)
export_path=$(mktemp)
lake env leanexport Conway99.ThinSchur -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
rm -f "$export_path"
```
