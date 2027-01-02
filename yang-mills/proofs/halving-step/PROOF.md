# One inequality would give the lattice gap at every coupling

For 4D SU(2) lattice gauge theory with the Wilson action a gap uniform in the volume is proved for $0\le\beta\le3/5$ ([square gap](../square-gap/)). This folder reduces all larger β to one inequality, in two versions. Neither version is **proved**, so there is no gap at any given β above 3/5 here. Without any assumption it shows only that the range goes a little beyond 3/5, by an amount that is not computed.

Let $Z_\beta(a,b,c,d)$ be the partition function on the periodic $a\times b\times c\times d$ lattice and
```math
D_t(\beta)=2\log Z_\beta(3t,3t,3t,t)-\log Z_\beta(3t,3t,3t,2t),
```
which is `rectDefect t β` in Lean. If $D_t(\beta)\le1/1000$ for one $t\ge3$, there is a gap at β uniform in the volume (`wilson_transferGap_of_defect`).

**Halving inequality** $H(B,\delta)$ (`Halving`). For all $\beta\ge B$ and all integers $t\ge3$
```math
D_{2t}(\beta)\le D_t(\beta-\delta).
```

**Theorem 1** (`defect_small_of_halving`). Let $\delta>0$ and suppose $H(B,\delta)$. If every $b\in[B-\delta,B)$ has some $t\ge3$ with $D_t(b)\le1/1000$, then so has every $\beta\ge B-\delta$.

**Theorem 2** (`volume_gap_of_halving`). If $H(3/5,\delta)$ holds for some $0<\delta\le3/5$, then the gap holds at every $\beta\ge0$.

Only small δ can work. For $\delta=3/5$ the inequality at $\beta=3/5$ would give $D_{2t}(3/5)\le D_t(0)=0$, while the defect is positive for β > 0.

*Proof.* If $\beta\ge B$, find $t$ for $\beta-\delta$ by induction on the number of steps and use $2t$ for β. Below $3/5$ the defect is small for some $t$ by the square gap.

So $B$ is the upper end of the unproved range: a proof of $H(B,\delta)$ leaves only the couplings between $3/5$ and $B$. No $B$ is proved.

## Without any assumption

Call β *small* if $D_t(\beta)\le1/1000$ for some $t\ge3$. A small β has a gap uniform in the volume (`gap_of_small`).

**Theorem 3** (`small_or_first_failure`). Either every $\beta\ge0$ is small, or there is a coupling $c>3/5$ such that every $\beta\in[0,c)$ is small and $D_t(c)>1/1000$ for all $t\ge3$.

**Corollary** (`exists_range_beyond`). There is a $B>3/5$ such that every $\beta\in[0,B]$ is small. The proof gives no value for $B$.

*Proof.* If $D_t(\beta)\le1/1000$ then $D_{4t}(\beta)\le97/100000$ (`defect_improve`). Since $D_{4t}$ is continuous in β, all couplings near β are small (`small_nearby`). So the set of couplings that are not small is closed. If it is not empty, let $c$ be its least element. The square gap gives $c>3/5$.

So $c$ is the first coupling at which this test fails for every box. It is not shown that the gap closes at $c$, or that there is a transition there. Proving the gap at every β this way means showing that no such $c$ exists.

## A criterion on the slope

The slope of the defect is an energy difference between the two boxes (`slope_eq`). With $e_{a,d}(\beta)$ the mean of $\tfrac12\mathop{\mathrm{tr}}U_p$ over all plaquettes of the $a\times a\times a\times d$ lattice,
```math
D_t'(\beta)=324\,t^4\bigl(e_{3t,t}(\beta)-e_{3t,2t}(\beta)\bigr).
```

**Slope bound** at $c$ (`SlopeBound`). There are $M$, $\varepsilon>0$ and $N$ such that $D_t'(\beta)\le M$ for all $t\ge\max(N,3)$ and all $\beta\in[c-\varepsilon,c]$ with $D_t(\beta)\le1/1000$.

**Theorem 4** (`small_of_slopeBound`). If the slope bound holds at every $c>3/5$, then every $\beta\ge0$ is small, so the gap holds at every β.

*Proof.* Otherwise take the $c$ of Theorem 3. A coupling $b< c$ close to $c$ is small, so there are arbitrarily large $t$ with $D_t(b)\le97/100000$. As long as $D_t\le1/1000$ its slope is at most $M$, so for $c-b$ small enough it is still below $1/1000$ at $c$, which contradicts the choice of $c$.

The slope bound is **not proved** at every $c>3/5$. It allows any constant $M$ and only concerns boxes whose defect is still tiny. But it is a criterion and not an easier problem: at a first failing $c$ it is false by Theorem 4's proof, and where the defect decays exponentially in $t$ around $c$ it is expected to hold, so asking for it at every $c$ is probably equivalent to the conclusion.

## What a proof has to use

- *Not only positivity and the group being compact.* For U(1) in four dimensions [Fröhlich and Spencer](https://scilit.com/publications/473f95ebe0ac8fed696e9c07ef60cf11) prove a massless phase at large β. The turning inequality of the [rough plaquettes](../rough-plaquettes/) uses only reflection positivity and averages over the group, so it cannot be enough by itself.
- *Not only that the group is nonabelian.* For SU(5) with the Wilson action [simulations](https://www.osti.gov/biblio/6447049) show a first-order transition at one intermediate β. At such a point the gap is not expected to be uniform in the volume. So a proof for all β has to use something about SU(2) at intermediate β, while a general argument can only cover $\beta\ge B$.

## Is the inequality true?

**Computed** ([code](../../experiments/halving_step.py), [simulation](../../experiments/thermal_defect.c)). None of this is a proof.

- **Large β, fixed $`t`$.** Outside the constant modes, doubling $t$ lowers the defect at every size computed. Relative to the step from 16 to 32 the change is −22.7, −19.3, −10.6, −3.3, −1.4 and −0.3 for $t=2,3,4,6,8,12$. The constant modes were not computed.
- **Simulation, $`t=2`$ to $`4`$.** The inequality holds for δ up to about 0.38 at β = 2.4, where it is tightest, and for larger δ elsewhere between 1.8 and 3.
- **Simulation, $`t=3`$ to $`6`$.** For β from 2.5 to 2.8 the inequality holds for δ up to 0.29 or more, with an error of about 0.05. At β = 2.4 and below the errors are as large as the defect for $t=6$, so nothing can be said there.
- **Critical couplings.** The coupling at which the defect rises is close to the deconfinement coupling for $t$ time slices. The published values 1.880, 2.177, 2.298 and 2.426 for $t=2,3,4,6$ ([hep-lat/9407019](https://arxiv.org/pdf/hep-lat/9407019)) and 2.5115 for $t=8$ ([hep-lat/9501036](https://arxiv.org/pdf/hep-lat/9501036)) move by 0.42, 0.25 and 0.21 when $t$ doubles. So δ cannot be much larger than 0.2.

**Not tested.** Steps from $t\ge4$, and small defects, which are the ones that matter for the bound $1/1000$. The simulation sees only defects larger than its errors of 2 to 6, and it takes the defect as 0 at the lowest β shown (1.8 for $t=4$, 2.1 for $t=6$).

## Lean

| File | Content |
|---|---|
| [FirstFailure.lean](lean/FirstFailure.lean) | Theorem 3 and its corollary |
| [DefectSlope.lean](lean/DefectSlope.lean) | The slope bound and Theorem 4 |
| [HalvingStep.lean](lean/HalvingStep.lean) | The inequality and Theorems 1 and 2 |
