# Transfer matrix gap for SU(2) lattice gauge theory up to β = 0.6

The question is whether four-dimensional lattice Yang–Mills theory with gauge group SU(2) and the Wilson action has a spectral gap uniform in the volume. This folder proves it for $0\le\beta\le3/5$, extending the range $\beta\le17/50$ of the [cube argument](../cube-gap/). This is still strong coupling. It says nothing about the continuum limit.

Let $T_\beta$, $\lambda_0$ and $\Omega$ be the transfer operator on $(\mathbb Z/n)^3$ for the action $\beta\sum_p\tfrac12\mathop{\mathrm{tr}}U_p$, its top eigenvalue and its vacuum, as in the [cube argument](../cube-gap/).

**Theorem.** Let $0\le\beta\le3/5$ and $a>0$. There are $n_0\ge3$ and $m>0$ such that for every $n\ge n_0$
```math
\big\|T_\beta/\lambda_0\ \text{restricted to}\ \Omega^\perp\big\|\le e^{-am}.
```
The same bound holds on each of the seven nontrivial $\mathbb Z_2^3$ electric flux sectors. (`wilson_volume_gap`, `wilson_fluxSector_gap`)

The proof gives $m=\log(125/98)/(t_0a)$ and $n_0=3t_0$ for an integer $t_0$ that depends on $\beta$ and is not computed. The number $a$ only sets the unit of $m$, because $T_\beta$ does not contain it. The bound on the flux sectors follows from the first one, since these sectors are orthogonal to $\Omega$.

## One plaquette

For $0\le b\le3/5$ and vectors $h_0,\dots,h_3\in\mathbb R^4$ with $|h_i|\le3$ let $\mu_{b,h}$ be the probability measure on $SU(2)^4$ with density proportional to
```math
\exp\Big(b\,\tfrac12\mathop{\mathrm{tr}}(U_0U_1U_2^{-1}U_3^{-1})+\sum_i h_i\cdot U_i\Big),
```
where $U\in SU(2)$ is read as a unit vector in $\mathbb R^4$. Let $Q_iF=F-E[F\mid U_j,\ j\ne i]$.

**Square loss.** Let $\ell_0=0.167672$ and $\ell_1=0.002254$. For all such $b,h$ and all continuous $F$
```math
\sum_{i\ne j}E[Q_iF\,Q_jF]\ \ge\ -\sum_i(\ell_0+\ell_1|h_i|^2)\,E[(Q_iF)^2].
```
(`Table.square_loss`) The same computation gives $`0.813202\,\mathop{\mathrm{Var}}(F)\le\sum_iE[(Q_iF)^2]`$. (`square_gap`)

## From one plaquette to every volume

Put $c(k)=1/(1+\sqrt{9+k^2})$ and $k_+=\max(k,0)$.

**Step 1. Frozen time links.** Fix all links in the time direction at arbitrary values. Each remaining link lies in exactly four spatial plaquettes and two time plaquettes, and a time plaquette has only two moving links. (`exact_counts`) All bounds below are uniform in the frozen values. In a cube the frozen links can be gauged to 1, so the cube average does not depend on them, and averaging over them gives the statement for the full measure. (`cube_constant`, `expect_near_of_fibres`)

**Step 2. The loss depends on the field.** Fix all links outside a plaquette $p$. The conditional law on $p$ is $\mu_{b,h}$, where $h_i$ is the sum of the staples of the other five plaquettes at the link $i$, each times its coupling. (`fibre_field`) In a spatial plaquette the loss at a link with field $h$ is $\ell_0+\ell_1|h|^2$. In a time plaquette it is $`b\,c\big((|h|-b)_+\big)`$, which is at most $t_0-t_1|h|^2$ with $t_0=0.152474$ and $t_1=0.003155$. (`pair_loss`, `time_price`) So strong fields cost more in space and less in time.

**Step 3. The budget of one link.** Let $s_1,\dots,s_6$ be the staple vectors at a link, $|s_q|\le\beta$, let $S$ be their sum and $h_q=S-s_q$. Then
```math
\sum_{q\ \text{space}}(25\beta^2-|h_q|^2)-\tfrac75\sum_{q\ \text{time}}(25\beta^2-|h_q|^2)
=\sum_{q\ \text{time}}\Big(\tfrac25|S-6s_q|^2+13(\beta^2-|s_q|^2)\Big)+\sum_{q\ \text{space}}(\beta^2-|s_q|^2)\ \ge0 .
```
Since $5t_1\le7\ell_1$, the six losses at a link add up to at most
```math
4(\ell_0+25\ell_1\beta^2)+2(t_0-25t_1\beta^2)=0.99999<1\qquad(\beta=3/5).
```
(`field_budget`, `toll_total`)

**Step 4. Decay and the gap.** Two links lie in at most one common plaquette, and links in no common plaquette satisfy $`E[Q_eF\,Q_fF]\ge0`$. Summing the local inequalities with weights $\alpha^{2\mathop{\mathrm{dist}}(o,e)}$, $\alpha>1$ close to 1, gives exponential decay of covariances with constants that do not depend on the box. (`Costs.weighted`, `decay_of_costs`) As in the [plaquette argument](../plaquette-gap/), this compares a box with a cube, makes the thermal defect small and gives the gap. $\qquad\blacksquare$ (`frozen_near_cube`, `defect_of_near_cube`, `volume_gap_of_near_cube`)

## The square loss

**Step 5. From pairs to a 4×4 condition.** For $i\ne j$ let $a_{ij}$, $b_{ij|l}$ and $d_{ij}$ bound the maximal correlation of $U_i$ and $U_j$ when both other links are fixed, when $U_l$ is fixed and the fourth link is integrated out, and when both are integrated out. Write $F=c+\sum_if_i(U_i)+y$ with $E[f_i]=0$ and $E[y\mid U_i]=0$ for every $i$. With $A=\max a_{ij}$ and $B=\max b_{ij|l}$
```math
\sum_i\big\|E[y\mid U_j,\ j\ne i]\big\|^2\le(2+2A+2B-2AB)\,\|y\|^2 .
```
(`complement_energy`) The projections of $f_i$ to the other links are bounded by chains such as
```math
\big\|E[f_i\mid U_j,U_k,U_l]\big\|^2\le\big\|E[f_i\mid U_l]\big\|^2+(b_{ik|l}^2+a_{ij}^2)\,\|f_i\|^2 .
```
The one-link parts $`\|E[f_i\mid U_j]\|\le d_{ij}\|f_i\|`$ stay in the computation, because their squares also appear with a favourable sign. What is left is a quadratic form in $`\|f_0\|,\dots,\|f_3\|`$. It is nonnegative if one explicit row inequality holds for each link and some positive vector $v$. This gives $`g\mathop{\mathrm{Var}}(F)\le\sum_iw_iE[(Q_iF)^2]`$ with weights $w_i\le1$. (`split_gap`, `gap_of_pairs`)

A weighted inequality of this kind gives the loss $1-g(2-w_i)$ at the link $i$, because $`\big\|\sum_iQ_iF-g(F-EF)\big\|^2\ge0`$. (`Weighted.loss`)

**Step 6. Two links.** For the SU(2) measure with density proportional to $e^{V\cdot U}$, the mean of a function with chordal Lipschitz constant 1 changes at rate at most $c(|V|)$ in $V$. (`cov_le_cap`, `transport`) So two links with coupling $b$ and fields $h_i,h_j$ have correlation at most
```math
b\,\sqrt{c\big((|h_i|-b)_+\big)\,c\big((|h_j|-b)_+\big)} .
```
(`linked_square`) This bounds $a_{ij}$.

**Step 7. Integrating links out.** Let $`\psi(s)=\log\int e^{\sqrt s\,u_0}dU`$ and $\kappa(s)=1/\big(2(\sqrt{9+s}+3)(1+\sqrt{9+s})^2\big)$. Then $0\le-\psi''\le\kappa$, and $\kappa$ is convex. Integrating out the link $k$ with $r=|h_k|$ gives again a plaquette term, with $U_k$ replaced by a constant and with the smaller coupling $`\theta=2br\,\psi'(r^2+b^2)`$. In the logarithm of the density the error lies between 0 and
```math
2(br)^2\big(\tfrac23\kappa(r^2+b^2)+\tfrac13\kappa((r-b)^2)\big)\,\tau^2,
```
where $\tau\in[-1,1]$ is the new plaquette trace. (`deriv_slope`, `bend_convex`, `tangent`, `integrate_sharp`) A second link is integrated in the same way. (`integrate_twice`) If a logarithm of a density changes by at most $e$, up to a constant, a correlation $\varrho$ becomes at most $(\varrho+\nu+\nu^2)/(1-\nu)$ with $\nu=e+e^2<1$. (`Linked.tilt`, `linked_near`) This bounds $b_{ij|l}$ and $d_{ij}$. (`pairs_of_grades`)

**Step 8. The table.** The interval $0\le|h|\le3$ is cut into 10 classes. For each class, and for each pair of classes, the constants of Steps 6 and 7 are rounded up to multiples of $10^{-6}$, and Lean checks the rational inequalities that define them. (`classes_sound`) Up to the order of the links there are 715 ways to assign classes to the four fields. For each of them Lean computes the row inequalities of Step 5 in integers and checks them. (`classes_good`, `Row.numbers`) The inequality for $t_0,t_1$ in Step 2 is checked on 300 intervals. (`time_grid`) These finite checks are evaluated by Lean's kernel. The script [field_table.py](../../experiments/field_table.py) writes the table. It proves nothing. $\qquad\blacksquare$ (`Table.square_loss`)

## Limits

- The smallest relative slack in the 715 checks is 0.0086. In floating point the same constants with 18 classes pass at $\beta=0.603$ and fail at $\beta=0.606$, so this version of the argument stops near $0.605$.
- The proof allows the loss $0.188$ at full field. The [computed loss](../../data/square_gap.txt) at $\beta=0.6$ is $0.126$. The difference is lost in the pair bounds of Steps 5 to 7.
- The gap is in lattice units, without a value for $t_0$. One fixed box has a gap for every $\beta>0$ ([`wilson_all_beta_finite_box_transferGap`](../../lean/MassGap/RouteAssembly/WallContraction.lean)). The content of the theorem is that $m$ does not depend on $n$.

## Other work

Shen, Zhu and Zhu ([arXiv:2204.12737](https://arxiv.org/abs/2204.12737)) prove exponential decay of correlations in infinite volume for a range that corresponds to $\beta<1/12$ here.

On paper the range $\beta\le3/5$ is not the largest. Three preprints from 2026 go further.

| Preprint | Setting | Range |
|---|---|---|
| [Yan](https://zenodo.org/records/24245672) | infinite volume | $0<\beta\le0.672487$ |
| [da Silva Junior](https://zenodo.org/records/25303933) | periodic cubes with even side at least $2^{29}$ | $0\le\beta\le0.6246$ |
| [Rajabu](https://zenodo.org/records/25503120) | periodic boxes with even sides at least $1012$ | $0\le\beta\le0.8123$ |

So for even $n$ the volume gap above also follows from the second and the third preprint. Their arguments for the gap were read step by step, and their finite counts and inequalities were recomputed with separate programs. No error was found. This is not a formal proof, and the argument above does not use them. In this folder the whole proof, including the analysis, is checked in Lean, and $n$ may be odd.

A further [record](https://zenodo.org/records/25434121) by Rajabu states the range $0<\beta\le0.81379$ for free boundary conditions. It was not checked.

## Lean

| File | Content |
|---|---|
| [SquareGap.lean](lean/SquareGap.lean) | The theorems |
| [CostDecay.lean](lean/SquareGap/CostDecay.lean) | From local inequalities with losses that depend on the state to decay of covariances |
| [FrozenTime.lean](lean/SquareGap/FrozenTime.lean), [FrozenCube.lean](lean/SquareGap/FrozenCube.lean) | Frozen time links, the budget of a link, comparison of a box with a cube |
| [StapleField.lean](lean/SquareGap/StapleField.lean) | The field of a plaquette as a sum of staples, the inequality of Step 3 |
| [FibreLoss.lean](lean/SquareGap/FibreLoss.lean), [PairLoss.lean](lean/SquareGap/PairLoss.lean), [TimePrice.lean](lean/SquareGap/TimePrice.lean) | Losses on fibres, the loss of a time plaquette |
| [PairCorrelation.lean](lean/SquareGap/PairCorrelation.lean) | Step 5 for abstract projections |
| [FieldTransport.lean](lean/SquareGap/FieldTransport.lean), [TwoLinks.lean](lean/SquareGap/TwoLinks.lean) | Step 6, and the change of a correlation under a small change of the density |
| [LogPartition.lean](lean/SquareGap/LogPartition.lean), [LinkIntegral.lean](lean/SquareGap/LinkIntegral.lean) | Step 7 |
| [LinkLayers.lean](lean/SquareGap/LinkLayers.lean), [SquareLevels.lean](lean/SquareGap/SquareLevels.lean), [FieldClasses.lean](lean/SquareGap/FieldClasses.lean) | The Hilbert space of one plaquette and its correlation bounds in terms of field classes |
| [RowCheck.lean](lean/SquareGap/RowCheck.lean), [RowNumbers.lean](lean/SquareGap/RowNumbers.lean) | The integer check of the row inequalities and its correctness |
| [FieldTable.lean](lean/SquareGap/FieldTable.lean), [ClassTable.lean](lean/SquareGap/ClassTable.lean) | The table and its correctness |
| [PlaquetteGap.lean](../plaquette-gap/lean/PlaquetteGap.lean) | Heat bath on SU(2) links, the defect criterion |
