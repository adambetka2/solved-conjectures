# Higher moments and Schur complements

[Statement and scope](../../PROOF.md) · The estimates below describe individual methods. See the [current bounds](../../PROOF.md#current-bounds) for the combined result.

## Rational moments and Schur complements

All statements are in `Conway99.Correspondence`. Let $\langle X,Y\rangle=\sum_{i,j}X_{ij}Y_{ij}$ (`entryPair`) on $`\mathrm{Matrix}\,V\,V\,\mathbb Q`$, with adjoint `dualMap` and trace $\mathop{\mathrm{tr}}$ over $`\mathrm{Matrix}\,V\,V\,\mathbb Q`$.

In [HigherMoments.lean](../../lean/Conway99/HigherMoments.lean), for any self-adjoint endomorphism $K$ (`dualMap K = K`), using an orthogonal basis for `entryPair` on $\mathop{\mathrm{range}} K$ (without spectral factorization over $\mathbb R$):

| Theorem | Hypothesis on $K$ | Rational lower bound on $\mathop{\mathrm{rank}} K$ |
| --- | --- | --- |
| `quad_rank_bound` | `dualMap K = K` | $z^{-2}\big(2z\mathop{\mathrm{tr}}K-\mathop{\mathrm{tr}}K^2\big)$ |
| `cubic_rank_bound` | `dualMap K = K`, $K\le I$ | $(1+2a)\mathop{\mathrm{tr}}K-(a^2+2a)\mathop{\mathrm{tr}}K^2+a^2\mathop{\mathrm{tr}}K^3$ |
| `quartic_rank_bound` | `dualMap K = K` | $2a\mathop{\mathrm{tr}}K-(a^2-2b)\mathop{\mathrm{tr}}K^2-2ab\mathop{\mathrm{tr}}K^3-b^2\mathop{\mathrm{tr}}K^4$ |
| `quintic_rank_bound` | `dualMap K = K`, $K\le I$ | $(1+2a)\mathop{\mathrm{tr}}K-(a^2+2a-2b)\mathop{\mathrm{tr}}K^2-(2ab-a^2+2b)\mathop{\mathrm{tr}}K^3-(b^2-2ab)\mathop{\mathrm{tr}}K^4+b^2\mathop{\mathrm{tr}}K^5$ |
| `sextic_rank_bound` | `dualMap K = K` | $2a\mathop{\mathrm{tr}}K-(a^2-2b)\mathop{\mathrm{tr}}K^2-(2ab-2c)\mathop{\mathrm{tr}}K^3-(b^2+2ac)\mathop{\mathrm{tr}}K^4-2bc\mathop{\mathrm{tr}}K^5-c^2\mathop{\mathrm{tr}}K^6$ |

For a self-adjoint positive semidefinite $K$ and any subspace $U$ on which $K$ is strictly positive (`∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)`), the rational Schur complement $S=K-KP_U^K$ (`schurComplement`) is defined via a $K$-orthogonal rational basis of $U$. It is self-adjoint (`schur_dual`), satisfies $0\le S\le K$ (`schur_nonneg`, `schur_le`), has $\ker S=\ker K\oplus U$ (`schur_ker`), and satisfies exact rank deflation (`schur_rank_eq`):
```math
\mathop{\mathrm{rank}}K=\dim U+\mathop{\mathrm{rank}}S.
```
The theorems `schur_quad_bound`, `schur_cubic_bound` and `schur_quartic_bound` combine exact deflation with the degree-$`2,3,4`$ moment bounds on $S$.

## Normalized square operator and centered identities

Let $A$ be the adjacency matrix, $L(X)=AX+XA+X$ (`shift`), $P$ the sign projection (`signProjection`), $\ell(X)=X\mathbf 1$ (`loads`), and $M$ the edge-symmetrizing projection (`edgeHalf`).

In [SquareOperator.lean](../../lean/Conway99/SquareOperator.lean), the 98-dimensional vertex-potential layer inside `signs G` has exact orthogonal projection
```math
V_\ell = B\circ\Bigl(-\tfrac1{44}E-\tfrac1{135}F\Bigr)\circ\ell\circ P
```
(`vertexLayer`), where $`E=\mathrm{projE}\,G`$ and $`F=\mathrm{projF}\,G`$. Subtracting it gives the orthogonal projection $P_0=P-V_\ell$ (`centeredSignProj`) onto `centeredSigns G` $`= \mathrm{signs}\,G\cap\ker\ell`$, with exact dimension (`centeredSigns_dimension`):
```math
\dim_{\mathbb Q}(\mathrm{centeredSigns}\,G)=1981.
```
The normalized operator $K_0=\frac1{49}P_0 L^2 P_0$ (`squareOperator`) is self-adjoint (`squareOp_dual`), satisfies $0\le K_0\le I$ (`squareOp_nonneg`, `squareOp_le_one`, via `shift_bound` in [RankEnergy.lean](../../lean/Conway99/RankEnergy.lean)), has kernel inside `centeredSigns G` equal to `squareSpace G` (`squareOp_ker_eq`), and gives the exact rank identity (`squareOp_rank`):
```math
\mathop{\mathrm{rank}}K_0 + m = 1981.
```
Applying `HigherMoments` yields `squareOp_quad_upper`, `squareOp_cubic_upper` and `squareOp_quartic_upper`.

Three exact structural identities are proved unconditionally in [SquareOperator.lean](../../lean/Conway99/SquareOperator.lean):

* `centered_sandwich_square`: for every symmetric $X$ with $\ell(X)=0$,
  ```math
  \langle X,AXA\rangle = -\tfrac{97}{8}\langle X,X\rangle + \tfrac{1}{2}\Bigl\|AX+XA+\tfrac{1}{2}X\Bigr\|_F^2.
  ```
* `centered_shift_square` and `squareOp_quadratic_form`: for every symmetric $X$ with $\ell(X)=0$,
  ```math
  \|LX\|_F^2 = 24\|X\|_F^2 + \langle X,LX\rangle + 2\langle X,AXA\rangle,
  ```
  so $`49\langle X,K_0 X\rangle = 24\|X\|_F^2 + \langle X,LX\rangle + 2\langle X,AXA\rangle`$ on `centeredSigns G`.
* `edge_shift_opposed_zero` and `edge_shift_reflection`: $M(LX)=0$ for every $`X\in\mathrm{signs}\,G`$, hence $M(L(Y-2PY))=M(LY)$ for every matrix $Y$.

## Thin sandwich factorization and exact Schur deflation

Let $\Theta$ be the thin projection (`thinProjection`, range `thinSpace G` of dimension $364$ by `thinSpace_dimension`), $O$ the opposite-edge operator (`opposite`), and $S_t=\partial\circ\mathrm{edgeSection}\circ\Theta$ (`thinSource`). In [ThinSchur.lean](../../lean/Conway99/ThinSchur.lean), for every thin matrix $B$ (`Thin G B`):

* `thin_sandwich_diag`: $(ABA)_{ii}=0$ for every vertex $i$.
* `thin_sandwich_edge`: $M(ABA)=OB-B$.
* `thin_shift_energy`: $`\|LB\|_F^2 = 22\|B\|_F^2 + 2\langle B,OB\rangle`$.
* `thin_sandwich_norm`: $`\|ABA\|_F^2 = 155\|B\|_F^2 + \langle B,OB\rangle`$.
* `thin_nonedge_norm`: $`\|ABA-M(ABA)\|_F^2 = 154\|B\|_F^2 + 3\langle B,OB\rangle - \|OB\|_F^2`$.
* `thin_sign_sandwich_bound` and `thin_operator_factorization`:
  ```math
  \|P(ABA)\|_F^2 \le 154\|B\|_F^2 + 3\langle B,OB\rangle - \|OB\|_F^2 \le \langle B,(11\Theta+\Theta O\Theta)(14\Theta-\Theta O\Theta)B\rangle.
  ```

On `thinSpace G`, $S_t B$ lies in `centeredSigns G` and satisfies $L(S_t B)=-LB$, giving (`thinSource_energy`, `thinSource_energy_opposite`)
```math
\langle S_t B, K_0(S_t B)\rangle = \tfrac1{49}\|LB\|_F^2 = \tfrac2{49}\bigl(11\|B\|_F^2+\langle B,OB\rangle\bigr).
```
Choosing a complement of `edgeKernel G` inside `thinSpace G` and mapping by $S_t$ produces `thinPositive G`, on which $K_0$ is strictly positive (`thinPositive_pos`), with exact dimension (`thinPositive_dim`)
```math
\dim_{\mathbb Q}(\mathrm{thinPositive}\,G)+k=364.
```
Its Schur complement $`S_{\mathrm{Th}}=\mathrm{thinSchur}\,h`$ satisfies (`thinSchur_rank`, `thinSchur_rank_le`)
```math
\mathop{\mathrm{rank}}S_{\mathrm{Th}} + m + 364 = 1981 + k,\qquad \mathop{\mathrm{rank}}S_{\mathrm{Th}} + m \le 1627,
```
together with unconditional parametric inequalities `thinSchur_quad_upper`, `thinSchur_cubic_upper`, `thinSchur_quartic_upper` and `thinSchur_quintic_upper`.

## Conditional thresholds and the degree-2 barrier

In [ThinSchur.lean](../../lean/Conway99/ThinSchur.lean), four conditional threshold theorems record explicit rational trace targets on $S_{\mathrm{Th}}$ (all four moment tuples satisfy the $[0,1]$ Hankel realizability conditions and match the Golay243 Schur moment ratios $s_2/s_1\approx 0.765$, $s_3/s_2\approx 0.837$, $s_4/s_3\approx 0.878$):

| Theorem | Rational moment hypotheses on $S_{\mathrm{Th}}$ | Polynomial parameters | Implied bound |
| --- | --- | --- | --- |
| `schur_target_617` | $\mathop{\mathrm{tr}}S_{\mathrm{Th}}\ge 769$, $\mathop{\mathrm{tr}}S_{\mathrm{Th}}^2\le 586$ | $z=\tfrac{19}{25}$ | $m\le 617$ |
| `cubic_target_493` | $\mathop{\mathrm{tr}}S_{\mathrm{Th}}\ge 770$, $\mathop{\mathrm{tr}}S_{\mathrm{Th}}^2\le 586$, $\mathop{\mathrm{tr}}S_{\mathrm{Th}}^3\ge 493$ | $a=2$ | $m\le 493$ |
| `quartic_target_426` | same, plus $\mathop{\mathrm{tr}}S_{\mathrm{Th}}^4\le 435$ | $a=\tfrac{39}{10},b=-\tfrac{31}{10}$ | $m\le 426$ |
| `quartic_target_394` | same, plus $\mathop{\mathrm{tr}}S_{\mathrm{Th}}^4\le 432$ | $a=\tfrac{43}{10},b=-\tfrac{18}{5}$ | $m\le 394$ |

By contrast, `quad_bound_ceiling` and `degree2_thin_barrier` prove that for every $z\in\mathbb Q$,
```math
2z(875-105)-\Bigl(658-\tfrac{105^2}{354}\Bigr)\le z^2(1627-681).
```
Thus, even assuming the ideal trace loss $a=105$ on the $354$ thin modes and zero prism/cube excess ($\mathop{\mathrm{tr}}K_0\le 875$, $\mathop{\mathrm{tr}}K_0^2\ge 658$), a degree-2 test that drops the off-diagonal coupling $`2\|P_1 K_0(I-P_1)\|_F^2`$ cannot prove $m\le 680$.
