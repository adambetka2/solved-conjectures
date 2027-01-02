# Wilson action under repeated blocking in four dimensions

Fix $N$ and an odd pitch $M=2m+1\ge3$. Let $B$ be the centred blocking map on $SU(N)$ lattice gauge fields on $\mathbb Z^4$. For each coarse link it averages the $M^4$ contours that leave the block root along a connector to an offset $s\in\{-m,\dots,m\}^4$, taking the axes in a fixed order, follow $M$ straight fine links and return along the same connector. Fix a choice of nearest unitary $Q$ for each average, including ties. For $N>0$ the map multiplies $Q$ by $\exp(-\operatorname{Log}(\det Q)/N)$ using the principal logarithm. The field is arbitrary. No plaquette is assumed small.

Write $S_L(U)=\sum_{x\in[0,L)^4}\sum_{\mu<\nu}\left(N-\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}U_{x,\mu\nu}\right)$ for the Wilson action of an $L$-periodic field.

**Theorem 1.** There is $A>0$, depending only on $N$ and $m$, such that for every depth $J$, every $L\ge1$ and every $LM^J$-periodic field $U$,
```math
S_L(B^JU)\le A\,S_{LM^J}(U).
```
([`centred_polar_bound`](lean/BlockingEnergy/Wilson.lean#L291))

**Theorem 2.** There is $B_0>0$, depending only on $N$ and $m$, such that for every depth $J\ge0$, every $L\ge1$, every $LM^J$-periodic field $U$ and every $\delta\ge0$, if $B_0\delta\le1$ and every plaquette of $U,BU,\dots,B^JU$ satisfies $\|U_p-1\|_F\le\delta$, then
```math
S_L(B^JU)\le(1+B_0\delta)\,S_{LM^J}(U).
```
([`centred_polar_regular`](lean/BlockingEnergy/Wilson.lean#L299))

The constants do not depend on $J$, $L$ or $U$. For $N\ge2$ the case $J=0$ shows $A\ge1$, so Theorem 1 is a uniform bound and not a contraction. The [general theorem](lean/BlockingEnergy/Wilson.lean#L181) allows any fixed nonempty finite family of connector words whose offsets are equidistributed modulo $M\ge3$, and any map onto $SU(N)$ that is within a fixed factor of the closest point near the group. Its constant also depends on these choices, but not on the words themselves once their number and maximal length are fixed. Averages over several connector paths are included when each path is used at both ends of the coarse link. There is a version for [summable action on $\mathbb Z^4$](lean/BlockingEnergy/Wilson.lean#L167). [`compact_bound`](lean/BlockingEnergy/Uniform.lean#L224) needs no rule at all for the blocked link where the contours are spread out, so an anchor fallback is covered.

The local form is [`local_bound`](lean/BlockingEnergy/Wilson.lean#L32). A plaquette at depth $J$ with $N-\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\ge\eta$ forces fine action at least $\eta/(2A)$ in the box of radius $(\ell+2M)(M^J-1)$ about its fine position, where $\ell$ bounds the connector length. The factor $2$ appears because the Lean sum runs over ordered pairs of directions.

## Why one step at a time is not enough

With $X$ the $\ell^2$ norm of $U_p-1$ and $\sigma$ its maximum, a single step gives $X'\le(M^{(4-d)/2}+C\sigma)X$ in dimension $d$. In three dimensions the [blocking note](../../quantum/docs/compact_geometry.md) of PR 59 uses the growth factor $\sqrt M$ to sum the errors as a geometric series. In four dimensions the factor is $1$. The comparison $x_{i+1}=x_i+Cx_i^2$ passes a fixed threshold after about $1/(Cx_0)$ steps, so this argument only forces raw action of order $J^{-2}$ behind a hard plaquette at depth $J$. At bare stiffness of order $J$ the cost would tend to zero. Theorem 1 removes the loss.

## Proof

**1. One step.** Let $\delta_x$ be the largest $\|U_q-1\|_F$ in the box of radius $\ell+2M$ about the fine root of a coarse plaquette $P$. Moving a straight contour along a connector sweeps elementary plaquettes, so all contours of one coarse link agree up to $2\ell M\delta_x$ ([`transport`](lean/BlockingEnergy/Paths.lean#L173), [`spread`](lean/BlockingEnergy/Step.lean#L123)). The connectors cancel around $P$ and leave an $M\times M$ square, which is an ordered product of conjugated plaquettes ([`contour_square`](lean/BlockingEnergy/Step.lean#L136), [`tile`](lean/BlockingEnergy/Tiles.lean#L109)). The projection moves the mean by a quadratic amount ([`mean_close`](lean/BlockingEnergy/Projection.lean#L155), [`polar_accurate`](lean/BlockingEnergy/Polar.lean#L92)). Hence, with isometries $T_i$ and up to a right unitary factor,
```math
V_P-1=\mathcal L_P+O(\delta_x^2),\qquad \mathcal L_P=\frac1{M^4}\sum_{i}T_i(U_{q_i}-1),
```
where $i$ runs over $M^4$ offsets and the $M^2$ plaquettes of each square ([`step`](lean/BlockingEnergy/Step.lean#L148)).

**2. Exact loss.** Each fine plaquette is used with total weight at most $M^{-2}$ ([`multiplicity`](lean/BlockingEnergy/Levels.lean#L104)). With $c_P=M^{-2}\mathcal L_P$ the variance identity gives
```math
\sum_q\|U_q-1\|^2-\sum_P\|\mathcal L_P\|^2=D\ \ge\ M^{-2}\sum_{P,i}\|T_i(U_{q_i}-1)-c_P\|^2 .
```
([`square_transfer`](lean/BlockingEnergy/Defect.lean#L50))

**3. The cubic sum is controlled from the coarse side.** Let $T=\sum_q\|U_q-1\|^3$ on plaquettes of size at most $\delta$. Splitting each term around $c_P$ gives
```math
T\le\frac4{M^2}\sum_P\|\mathcal L_P\|^3+8\delta D .
```
([`cube_transfer`](lean/BlockingEnergy/Defect.lean#L79)) Since $M\ge3$, this yields $T_i\le\tfrac89T_{i+1}+\varepsilon T_i+8\delta D_i$ between consecutive depths, while the action obeys $X_{i+1}^2+D_i\le X_i^2+CT_i$ ([`level`](lean/BlockingEnergy/Levels.lean#L240)). A curvature wave is either still spread over many blocks, and then its cubic sum grows at the next depth, or it is resolved by the block, and then it loses action. The proof bounds the cubic sum over the first $J$ steps by $\sum_iT_i\le C\delta X_0^2$ with $C$ independent of $J$ ([`descent`](lean/BlockingEnergy/Defect.lean#L144)). The conclusion of `descent` bounds $X_J^2$ and $\sum_{i<J} D_i$, giving Theorem 2.

**4. Exceptional regions.** Call a plaquette bad if it exceeds $\delta$ or if its box contains a bad plaquette one level finer. Steps 2 and 3 run on the good plaquettes. A bad plaquette whose box was good is a birth. It removes at least $\delta^2/4$ from $D_i$, and births at different places and depths use disjoint parts of $\sum_iD_i$. The number of births at depths $1$ through $J$ is at most $C\delta^{-2}$ times the original action ([`chain`](lean/BlockingEnergy/Uniform.lean#L146)). Each initially bad plaquette contributes more than $\delta^2$ to the initial squared norm and is counted separately. At depth $J$ the descendants of a birth at depth $i$ have positions $x$ with $|M^{J-i}x-z|\le(\ell+2M)M^{J-i}$, which leaves a bounded number of them, however large $J-i$ is ([`birth_trace`](lean/BlockingEnergy/Uniform.lean#L74), [`bad_count`](lean/BlockingEnergy/Uniform.lean#L108)). Each costs at most $4N$. This proves the local bound on $\mathbb Z^4$.

**5. Periodic fields.** Apply the local bound to $k^4$ periods. The fine box has at most $(k+2R)^4$ periods, with $R$ fixed. Divide by $k^4$ and let $k\to\infty$ ([`torus_transfer`](lean/BlockingEnergy/Periodic.lean#L78)). $\qquad\blacksquare$

## Scope

This is a partial result for the blocking programme of PR 59. It is a deterministic statement about the actual compact map.

- It does not bound the probability of a hard plaquette. The ancestor box carries typical fluctuation action proportional to its number of links, far above $\eta$ times the stiffness.
- Theorem 2 assumes that the field is small at every depth. Theorem 1 does not.
- The lattice is isotropic with equal periods. There are no separate electric weights and no holonomy variables, so the mixed rows of the PR 59 note are not covered.
- Averaging the two connectors of a coarse link independently is not covered.
- It does not bound signed activities, normalizing factors or effective actions, and it does not prove the recurrence in [compact normalization](../../quantum/docs/compact_normalization.md).
- The constant $A$ is explicit in terms of the accuracy of the projection, and very large. It has not been optimized.

## Prior work

A search on 2 January 2027 found no earlier statement of Theorems 1 and 2. It is not a proof of priority.

Uniform control of the normalized blocked density at every depth is a different and stronger kind of result, and it has been announced with public Lean proofs by OpenAI.

- [OpenAI-YM-20261104](https://github.com/yang-mills-group/OpenAI-YM-20261104) treats pure Yang–Mills for compact groups with simple nonabelian Lie algebra.
- [OpenAI-QCD-20261104](https://github.com/yang-mills-group/OpenAI-QCD-20261104) treats $SU(3)$ with six flavours of Wilson fermions, with a tuned bare mass trajectory. The [assessment of 25 November 2026](https://github.com/yang-mills-group/QCD/blob/main/docs/assessment-1.pdf) lists open questions about its physical normalization.
- The [manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115) contains the corresponding informal proofs. Its block kernel and large-field estimate are different from the map and the argument used here.

## Lean

| File | Content |
|---|---|
| [Paths.lean](lean/BlockingEnergy/Paths.lean) | Lattice words, holonomies, strips |
| [Tiles.lean](lean/BlockingEnergy/Tiles.lean) | Expansion of an $M\times M$ square |
| [Step.lean](lean/BlockingEnergy/Step.lean) | Contour averages and one blocking step |
| [Defect.lean](lean/BlockingEnergy/Defect.lean) | Variance identity, cubic bound, summation over depths |
| [Levels.lean](lean/BlockingEnergy/Levels.lean) | Counting and the one-level inequality |
| [Uniform.lean](lean/BlockingEnergy/Uniform.lean) | Exceptional plaquettes and all depths |
| [Projection.lean](lean/BlockingEnergy/Projection.lean) | $SU(N)$, closest-point projection, quadratic accuracy |
| [Polar.lean](lean/BlockingEnergy/Polar.lean) | Closest unitary matrix with determinant correction |
| [Periodic.lean](lean/BlockingEnergy/Periodic.lean) | Transfer to tori |
| [Wilson.lean](lean/BlockingEnergy/Wilson.lean) | The Wilson action and the theorems |
| [Audit.lean](lean/BlockingEnergy/Audit.lean) | Axiom check of the main theorems |

Build with `lake build BlockingEnergy`. Check the axioms and replay the proofs in the kernel with `sh scripts/run.sh BlockingEnergy yang-mills/proofs/blocking-energy/lean/BlockingEnergy none`. The theorems use only `propext`, `Classical.choice` and `Quot.sound`. A separate agent that had not seen the proof translated the statements back into words and found no definitional error.

Adam Betka directed the research. Claude Opus 5.6 found the argument and wrote the Lean proof.
