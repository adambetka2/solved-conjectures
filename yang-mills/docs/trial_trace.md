# One box and a trial vector

For the [Wilson transfer operator](../lean/MassGap/VolumeGap/TransferOperator.lean), seek a sufficient condition for the volume-uniform SU(2) lattice gap at fixed coupling. Use a Rayleigh lower bound at spatial side $p$ and a single partition function at time $s$. Raise the positive excited trace to the power $k$, then grow the spatial box to $3ks$ using [thermal convexity](../quantum/lean/Gromov/Quantum/ThermalSharp.lean). The missing input is a rigorous small trace excess for the selected coupling.

## Criterion

In [`TrialTrace.lean`](../lean/MassGap/VolumeGap/TrialTrace.lean), `YMMassGap.VolumeGap.wilson_transferGap_of_trial` has the following hypotheses. Take $\beta\ge0$, time spacing $a>0$, integers $s\ge3,\ k\ge1$, put $t=ks$ and choose $t< p\le3t$. On the spatial torus of side $p$ take a nonzero real $L^2$ vector $v$ and a number $R>0$ with
```math
R\|v\|^2\le\langle v,T_pv\rangle.
```
Here $T_p$ is the Wilson transfer operator before restriction to the physical space. With $Z$ the periodic partition function on $p^3\times s$, the required test is
```math
2000(2t)^3\left(\frac{Z}{R^s}-1\right)^k\le(p-t)^3.
```
Then on every spatial side $n\ge3t$ the physical transfer satisfies [`TransferGap`](../lean/MassGap/VolumeGap/Statement.lean) with $m=\log(125/98)/(ta)$.

For example, $s=3,\ k=2,\ p=12$ would require $Z/R^3-1\le1/\sqrt{16000}$ on a $12^3\times3$ box, and give the conclusion for all $n\ge18$. This is an example of the required precision. No computation of $Z$ or $R$ at a new coupling is claimed.

## Argument

The Rayleigh bound gives $R\le\lambda_0$. With $r_i$ the excited eigenvalue ratios,
```math
0\le\sum_i r_i^s=Z/\lambda_0^s-1\le Z/R^s-1.
```
Each term is bounded by the whole sum. Raising to the power $k$ therefore bounds $\sum_i r_i^t$, hence also $\log(1+\sum_i r_i^t)$ (`trace_power`). Spatial convexity in each of the three axes costs a factor $2t/(p-t)$ per axis (`grow_seed`). Twice the resulting bound dominates the two-time defect on side $3t$. The test makes that defect at most $1/1000$, as needed by `wilson_transferGap_of_defect`.

The [dGTG projection argument](../proofs/dp-holonomy/PROOF.md) suggests removing a component invisible to the transfer. If $T_pu=0$, $v-u\perp u$ and $`\|u\|<\|v\|`$, then `projected_trial` allows the test with denominator $`\|v\|^2-\|u\|^2`$ and the original numerator. This condition on $u$ must be verified for the actual operator.

[OpenAI's interpolation theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L202-L243) interpolates Fourier data at Artin zeros. A positive measure on $[0,1]$ cannot realize arbitrary signed moments. Here the available operation is a one-sided estimate on positive spectral moments. The proof uses the existing Wilson theory and no arithmetic hypothesis.

A second box is unnecessary for this sufficient condition. The trial estimate can be demanding because even a small relative error in $R$ is compounded over $s$ steps. The test is for fixed coupling and supplies no continuum limit. Build with `lake build +MassGap.VolumeGap.TrialTrace`.
