# Rough plaquettes are rare at every coupling in 4D SU(2) lattice gauge theory

This is a partial result about the Wilson measure. It is not a mass gap. No gap is proved at weak coupling here or elsewhere in this repository, and the proved range of the [gap theorem](../cube-gap/) still ends at small β.

**Setting.** Let $N\ge4$ be even and let $`\langle\cdot\rangle_\beta`$ be the expectation in the SU(2) Wilson measure on the periodic lattice $`(\mathbb Z/N)^4`$, with density proportional to $`\exp(\beta\sum_p\tau_p)`$ with respect to Haar measure on every link, where $`\tau_p=\tfrac12\mathop{\mathrm{tr}}U_p`$. A *plaquette* is a site together with a pair of different directions, so all six orientations are allowed. The *defect* of $p$ is $1-\tau_p\in[0,2]$.

**Theorem 1** ([`wilson4D_large_field_rare`](../../lean/MassGap/ScaleAnomaly/RoughPlaquettes.lean)). For all $\beta\ge0$, $\eta\ge0$ and every set $A$ of plaquettes
```math
\mathbb P_\beta\bigl(1-\tau_p\ge\eta\ \text{ for all }p\in A\bigr)\le\bigl((1+4\beta\eta)\,e^{-\beta\eta}\bigr)^{|A|}.
```
The sharper bound with the rate $`\min\bigl(e^{-2\beta(\eta-1)},\,e^{\beta\eta(1-\eta)}/\mathrm{shc}(\beta\eta(2-\eta))\bigr)`$, $`\mathrm{shc}(y)=\sinh(y)/y`$, also holds ([`wilson4D_rough_rare`](../../lean/MassGap/ScaleAnomaly/RoughPlaquettes.lean)).

**Theorem 2** ([`wilson4D_rough_thresholds`](../../lean/MassGap/ScaleAnomaly/RoughClusters.lean)). The probability that every plaquette of $A$ has defect at least $\eta$ is at most $r^{|A|}$ in each of these cases.

| $\eta$ | $r$ | proved for | earlier theorem |
|---|---|---|---|
| 3/2 | 1/10 | β ≥ log 10 = 2.302… | β ≥ 8 |
| 1 | 3/4 | β ≥ 1.36 | β ≥ 10 |
| 1 | 1/9 | β ≥ 4.37 | β ≥ 12 |
| 1 | 1/180 | β ≥ 8 | β ≥ 15 |
| 3/2 | 1/300000 | β ≥ 10.23 | β ≥ 15 |

The last column is [`wilson4D_rough_plaquette_bound`](../../lean/MassGap/ScaleAnomaly/WeakCouplingTopBound.lean), which allows only plaquettes of one orientation.

**Theorem 3** ([`wilson4D_large_field_chain`](../../lean/MassGap/ScaleAnomaly/RoughClusters.lean), [`wilson4D_rough_chain_decay`](../../lean/MassGap/ScaleAnomaly/RoughClusters.lean)). Let $p_0$ be a plaquette and $n\ge0$. Consider the event that there are different plaquettes $p_0,p_1,\dots,p_n$, each sharing a link with the one before, all with defect at least $\eta$. If $\beta\eta\ge6.3$ its probability is at most $r(20r)^n$ with $r=(1+4\beta\eta)e^{-\beta\eta}$, and $20r<1$. If $\eta=\tfrac32$ and $\beta\ge3$ it is at most $e^{-\beta}(20e^{-\beta})^n$, and $20e^{-\beta}<1$.

**Theorem 4** ([`wilson4D_mean_plaquette_ge`](../../lean/MassGap/ScaleAnomaly/RoughClusters.lean)). For all $\beta\ge0$ and every plaquette $p$
```math
\beta\,\langle\tau_p\rangle_\beta\ \ge\ \log\int_{SU(2)}e^{\beta\frac12\mathrm{tr}v}\,dv .
```

None of the constants depends on $N$. The bounds also hold for a blocked field, see [below](#after-blocking).

## Proof

For an angle $\varphi$ and $s\in[-1,1]$ let
```math
K_\varphi(s)=e^{\beta s\cos\varphi}\,\mathrm{shc}\bigl(\beta\sin\varphi\sqrt{1-s^2}\bigr),
```
so $K_0(s)=e^{\beta s}$. For an assignment $\alpha$ of angles to plaquettes let $`Z(\alpha)=\int\prod_pK_{\alpha(p)}(\tau_p)`$, so $Z(0)$ is the partition function.

**Step 1. Turning a plaquette.** Let $k_\varphi$ be a group element with $`\tfrac12\mathrm{tr}\,k_\varphi=\cos\varphi`$. Averaging over its conjugacy class gives
```math
\int_{SU(2)}\exp\bigl(\beta\tfrac12\mathrm{tr}(hk_\varphi h^{-1}W)\bigr)\,dh=K_\varphi\bigl(\tfrac12\mathrm{tr}W\bigr).
```
For $\varphi=\pi$ this is $e^{-\beta s}$. (`class_integral`, `classFn_pi`)

**Step 2. Reflection.** Reflect the lattice in time through the two planes halfway between time slices. A plaquette that crosses a plane has two links parallel to it, one on each side. For bounded gauge invariant functions $G,H$ of the links on one side let $\langle G,H\rangle$ be the integral of $G(U)$, $H$ at the reflected field, and $e^{\beta\tau_p}$ for the crossing plaquettes. By [link reflection positivity](../../lean/MassGap/PlaquetteDecay/AllBetaPositivity.lean) $\langle H,H\rangle\ge0$. Let $T$ replace every link $U_e$ next to a plane by $hk_\varphi h^{-1}U_e$, with the angle of its crossing plaquette, and average over all $h$. By Step 1, $\langle TG,H\rangle$ is the same integral with $e^{\beta\tau_p}$ replaced by $K_\varphi(\tau_p)$ on the crossing plaquettes, so $T$ is symmetric. By Cauchy–Schwarz $a_n=\langle T^nH,T^nH\rangle$ satisfies $a_{n+1}^2\le a_na_{n+2}$, and $a_n$ is bounded, so $a_1\le a_0$. Now $Z(\alpha)=\langle TG,H\rangle$, where $G$ and $H$ are the products of the weights on the two sides, so $Z(\alpha)^2\le\langle G,G\rangle\langle H,H\rangle$, that is
```math
Z(\alpha)^2\le Z(\alpha^+)\,Z(\alpha^-),
```
where $\alpha^+$ and $\alpha^-$ copy one side of $\alpha$ to the other and are 0 on the crossing plaquettes. (`layerForm_cs`, `layerForm_contract`, `angle_reflection_step`)

**Step 3. Comparison.** $Z(\alpha)\le Z(0)$ for every $\alpha$. Among all assignments with values in the finite set $`\{0\}\cup\{\alpha(p)\}`$ take those with the largest $Z$, and among them one, $\alpha$, with the fewest plaquettes marked as changed. If a plaquette is marked, permute the directions and shift the lattice so that it crosses the reflection plane. By Step 2 both $\alpha^+$ and $\alpha^-$ have the largest $Z$ as well. The numbers of marks satisfy $m(\alpha^+)+m(\alpha^-)=2m(\alpha)-2c$, where $c\ge1$ is the number of marked crossing plaquettes, so one of them has fewer marks, a contradiction. (`changeCount_split`, `anglePartition_le`)

**Step 4. Rates.** Step 3 says
```math
\Bigl\langle\prod_{p\in A}e^{-\beta\tau_p}K_{\alpha(p)}(\tau_p)\Bigr\rangle_\beta\le1 .
```
With $\varphi=\pi$ each factor is $e^{-2\beta\tau_p}$, which is at least $e^{2\beta(\eta-1)}$ when $\tau_p\le1-\eta$. With $\cos\varphi=1-\eta$ each factor is, on the same event, at least its value at $\tau_p=1-\eta$, which is $`e^{-\beta\eta(1-\eta)}\mathrm{shc}(\beta\eta(2-\eta))`$. The bound $`e^y\le(1+2y)\,\mathrm{shc}(y)`$ gives the rate in Theorem 1. For $\eta>2$ the event is empty. (`wilson4D_class_moment`, `class_min`, `classRate_le`, `wilson4D_rough_of_factor`)

**Step 5. Thresholds.** The first line of the table is $e^{-\beta}\le\tfrac1{10}$. The others use finitely many terms of the series $\mathrm{shc}(y)=\sum_ky^{2k}/(2k+1)!$ and rational bounds for the exponential. (`shc_ge_series`, `roughRate_thresholds`)

**Step 6. Chains.** Every link lies in 6 plaquettes, so a plaquette shares a link with at most $4\cdot5=20$ others. There are at most $20^n$ chains, and each has probability at most $r^{n+1}$. (`card_adjacent_le`, `rough_chain_of_rate`)

**Step 7. Mean plaquette.** Use Step 4 with one plaquette and average $\varphi$ so that $k_\varphi$ is Haar distributed. The average of $K_\varphi(s)$ is $c=\int e^{\beta\frac12\mathrm{tr}v}dv$ for every $s$, so $\langle e^{-\beta\tau_p}\rangle_\beta\le1/c$, and Jensen's inequality gives Theorem 4. $\qquad\blacksquare$ (`integral_class_haar`, `expect_exp_neg_le`)

## After blocking

Let the coarse lattice have side $L\ge2$ and the fine one side $2L$. The coarse link $V_c$ in direction $\mu$ from $x$ is drawn near the product $B_c(U)$ of the two fine links from $2x$ to $2x+2\mu$, independently for all $c$ given $U$, with density $`e^{\lambda\frac12\mathrm{tr}(V_c^{-1}B_c(U))}/c_0(\lambda)`$, where $`c_0(\lambda)=\int e^{\lambda\frac12\mathrm{tr}v}dv`$. This is the single-line block step of [`scale_step`](../../lean/MassGap/WeakCoupling/ScaleStep.lean). The law of $V$ when $U$ has the Wilson measure is the [`blockedField`](../../lean/MassGap/ScaleAnomaly/BlockedPlaquettes.lean), with density [`coarseWilsonDensity4`](../../lean/MassGap/ScaleAnomaly/BareWilsonUV.lean) (`blockedField_wilson`).

**Theorem 5** ([`wilson4D_defect_moment`](../../lean/MassGap/ScaleAnomaly/DefectMoments.lean)). For $\beta\ge0$, $\alpha>0$ and every set $A$ of plaquettes
```math
\Bigl\langle\exp\Bigl((\beta-\alpha)\sum_{p\in A}(1-\tau_p)\Bigr)\Bigr\rangle_\beta\le\Bigl(\frac{\alpha+\beta}{\alpha}\Bigr)^{\frac32|A|} .
```

**Theorem 6** ([`wilson4D_blocked_rough_rare`](../../lean/MassGap/ScaleAnomaly/RepeatedBlocking.lean)). If $\beta>0$ and $\lambda\ge12\beta$, then for every η and every set $A$ of coarse plaquettes the blocked field satisfies
```math
\mathbb P\bigl(1-\tfrac12\mathop{\mathrm{tr}}V_P\ge\eta\ \text{ for all }P\in A\bigr)\le\bigl(1458\,e^{-\beta\eta/12}\bigr)^{|A|}.
```
For $\eta=\tfrac32$ this is at most $10^{-|A|}$ when $\beta\ge77$ (`wilson4D_blocked_rough_tenth`).

**Theorem 7** ([`wilson4D_repeated_rough_rare`](../../lean/MassGap/ScaleAnomaly/RepeatedBlocking.lean)). Start from the Wilson measure on a lattice of side $2^nL$ with $L\ge2$, $n\ge1$, and block $n$ times, each time with a pin $\lambda_j\ge12\beta$. The field on the lattice of side $L$ satisfies
```math
\mathbb P\bigl(1-\tfrac12\mathop{\mathrm{tr}}V_P\ge\eta\ \text{ for all }P\in A\bigr)\le\bigl(7^{4^n}e^{-\beta\eta/(2\cdot6^n)}\bigr)^{|A|}.
```

The constants do not depend on $L$. They get worse with every step: for $\eta=\tfrac32$ the bound is below 1 for $`\beta>\tfrac43\,24^n\log7`$, which is about 62, 1495 and 35900 for $n=1,2,3$. For a given β it is useful only for about $`\log\beta/\log24`$ steps. The step keeps the fine links on the lines through the coarse sites and adds noise. It does not average over parallel lines, and the blocked field is not claimed to have a Wilson measure.

**Step 8. Moments.** In Step 3 let $k_\varphi$ have density $e^{\alpha\frac12\mathrm{tr}k}/c_0(\alpha)$. The average of $K_\varphi(s)$ is $c_0(R)/c_0(\alpha)$ with $R^2=\alpha^2+\beta^2+2\alpha\beta s$, because the sum of the vector $\alpha\cdot1$ and a vector of length β has length $R$. Now $R\ge\beta+\alpha s$, $c_0(r)e^{-r}$ decreases and $c_0(r)e^{-r}r^{3/2}$ increases in $r$. Together these give $`e^{(\beta-\alpha)(1-s)}\le(\frac{\alpha+\beta}\alpha)^{3/2}e^{-\beta s}c_0(R)/c_0(\alpha)`$. (`c0_scaling`, `integral_pull_class`, `exp_defect_le`, `wilson4D_pull_moment`)

**Step 9. One block step.** Let $`\rho(g)=\sqrt{1-\tfrac12\mathrm{tr}\,g}`$. It satisfies $\rho(gh)\le\rho(g)+\rho(h)$ and does not change under conjugation. The loop of the $B_c$ around a coarse plaquette is a product of conjugates of the four fine plaquettes inside, so
```math
1-\tfrac12\mathop{\mathrm{tr}}V_P\le12\sum_{c\in\partial P}\bigl(1-\tfrac12\mathop{\mathrm{tr}}V_c^{-1}B_c\bigr)+6\sum_{p\subset P}(1-\tau_p).
```
Multiply by $b=\beta/12$, sum over $A$ and exponentiate. The fine plaquettes are all different, and Theorem 5 with $\alpha=\beta/2$ gives at most $(3\sqrt3)^{4|A|}$. The links $c$ are independent, each lies in at most 6 plaquettes, and their factors give at most $2^{|A|}$ when $\lambda\ge144b$. Then $2(3\sqrt3)^4=1458$, and Chebyshev's inequality gives Theorem 6. (`span_mul_le`, `coarse_loop_span`, `defect_coarse_le`, `subPlaq_injective`, `noise_pow_le`, `blocked_defectMoments`, `rare_of_defectMoments`)

**Step 10. Repetition.** The hypothesis and the conclusion of the step have the same form: a moment bound with exponent $6b$ and constant $G$ becomes one with exponent $b$ and constant $2G^4$. $\qquad\blacksquare$ (`blockedTimes_moments`, `stepCost_iterate_le`)

## Earlier work

Bounds of this type are not new. β is converted to the convention above.

- Mack and Petkova ([DESY 79/22](https://lib-extopc.kek.jp/preprints/PDF/1979/7905/7905357.pdf), inequality (5.8)) bound the probability that $\mathop{\mathrm{tr}}U_p<0$ on every plaquette of a set $T$ by $`(C_\varepsilon e^{-\beta(1/24-\varepsilon)})^{|T|}`$. They use chessboard estimates and do not give the constant. For this event Theorem 1 with $\eta=1$ gives $(1+4\beta)e^{-\beta}$ per plaquette. Their first paper, to which they refer for the method, was not available to us.
- An unmerged [Lean pull request](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/pull/4) of December 2026 (`peierls_global`) has a bound for every set of plaquettes and every η with explicit constants. Per plaquette it is $e^{-\beta\eta/10}$ times a constant that depends on η, once β is large enough. We read the statement and did not build it. Nothing is taken from it.
- Tomboulis ([arXiv:0707.2179](https://arxiv.org/pdf/0707.2179), IV.1) proves $Z(\alpha)\le Z(0)$ by reflection positivity when $\alpha=\pi$ on a stack of plaquettes that one hyperplane cuts in half, and $\alpha=0$ elsewhere. His II.1 bounds the partition function from below by the product of the one-plaquette integrals. Together with convexity in β this also gives Theorem 4.

We found no earlier statement of $Z(\alpha)\le Z(0)$ for arbitrary angles on arbitrary plaquettes, or of the rate $e^{-\beta\eta}$ of Theorem 1. The search did not reach all of the older literature, so this is not a claim that they are new.

## What this gives the weak-coupling program

The tool [`mean_decay`](../../lean/MassGap/WeakCoupling/RoughSpots.lean) of the [weak-coupling step](../weak-coupling-step/) assumes $P(A\subseteq B)\le\varepsilon^{|A|}$ for the set $B$ of rough spots. For the plaquettes of the Wilson measure with defect at least $\eta$ this assumption is now a theorem with $\varepsilon=(1+4\beta\eta)e^{-\beta\eta}$ at every β. For the block step the rough spots are those of the coarse field, and Theorem 6 gives $`\varepsilon=1458\,e^{-\beta\eta/12}`$ for the single line.

**Not proved.**

- A mass gap at any β above the range of the cube argument. So there is no coupling $\beta_1$ for which a gap is known for all $\beta\ge\beta_1$, and Theorems 1 to 4 do not give one. For three and more dimensions a gap of the Wilson measure with equal couplings is known only at small β ([Shen, November 2026](https://arxiv.org/abs/2611.39042), abstract). The continuum [construction by OpenAI](https://github.com/yang-mills-group/OpenAI-YM-20261028) states that a positive mass gap is outside its scope.
- The other assumption of `mean_decay`, the bound on the influence of one step. A computation indicates that it [fails at large β](../weak-coupling-step/PROOF.md#influence-between-blocks-is-too-large) for the natural blocks.
- Theorem 6 for the averaged coarse link that the [weak-coupling step](../weak-coupling-step/) now uses.
- Constants in Theorem 7 that do not get worse with the number of steps.
- Anything about the fine field with the coarse field held fixed.
- Clusters connected only through corners, and odd $N$.

The bounds say nothing where the rate is at least 1. For $\eta=1$ the rate of Theorem 2 tends to 1 as $\beta\to0$, and the rate of Theorem 1 is below 1 only for $\beta\eta$ above about 2.34.

## Lean

| File | Content |
|---|---|
| [ClassKernel.lean](../../lean/MassGap/ScaleAnomaly/ClassKernel.lean) | $K_\varphi$, the class average and its minimum |
| [PlaquetteChessboard.lean](../../lean/MassGap/ScaleAnomaly/PlaquetteChessboard.lean) | Chessboard estimate and lattice symmetries, moved out of `WeakCouplingTopBound.lean` |
| [PlaquetteIndex.lean](../../lean/MassGap/ScaleAnomaly/PlaquetteIndex.lean) | Plaquettes of all orientations and $Z(\alpha)$ |
| [ReflectionLayer.lean](../../lean/MassGap/ScaleAnomaly/ReflectionLayer.lean) | Crossing plaquettes and the two sides of the reflection |
| [CouplingStep.lean](../../lean/MassGap/ScaleAnomaly/CouplingStep.lean) | Step 2 |
| [CouplingComparison.lean](../../lean/MassGap/ScaleAnomaly/CouplingComparison.lean) | Step 3 |
| [RoughPlaquettes.lean](../../lean/MassGap/ScaleAnomaly/RoughPlaquettes.lean) | Step 4 and Theorem 1 |
| [RoughClusters.lean](../../lean/MassGap/ScaleAnomaly/RoughClusters.lean) | Steps 5 to 7 and Theorems 2 to 4 |
| [DefectMoments.lean](../../lean/MassGap/ScaleAnomaly/DefectMoments.lean) | Step 8 and Theorem 5 |
| [BlockedPlaquettes.lean](../../lean/MassGap/ScaleAnomaly/BlockedPlaquettes.lean) | The blocked field and Step 9 |
| [RepeatedBlocking.lean](../../lean/MassGap/ScaleAnomaly/RepeatedBlocking.lean) | Step 10 and Theorems 6 and 7 |
