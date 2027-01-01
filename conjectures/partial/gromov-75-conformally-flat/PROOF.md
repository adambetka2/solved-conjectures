# Gromov 75 · Conformal decompositions and weighted pullbacks

**Partial result.** Let $s_n=n(n+1)/2$. For every smooth symmetric matrix field on $\mathbb R^n$ and every point $x_0$ where it is positive definite, the following [statements](lean/ConformalDecomposition/Statement.lean) give decompositions on some open neighborhood $O$ of $x_0$. The functions defining each decomposition are smooth on $\mathbb R^n$. The equalities, strict positivity of the weights and any rank conditions are required on $O$.

| Lean theorem | Hypotheses and local conclusion |
|---|---|
| [`universal_local_conformally_flat`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge2$ and $p(n+1)\ge s_n+n$. There are $p$ summands $\psi_\nu^2(Df_\nu)^T Df_\nu$, each with $\psi_\nu>0$ and $\det Df_\nu\ne0$. |
| [`universal_local_grouped_pullbacks`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge1$ and prescribed $q_\nu\ge1$ with $\sum_\nu(q_\nu+1)\ge s_n+n$. The same formula holds with $f_\nu$ valued in $\mathbb R^{q_\nu}$, without a rank requirement. |
| [`universal_local_weighted_pullbacks`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge1$ and $a+d\ge s_n+n$. Assign each of the $d$ scalar potentials to a weight or to the unit coefficient, using all $a$ weights. Then $g=\sum_r b_r\,dz_r\otimes dz_r$ with $b_r=1$ or $b_r=w_{c(r)}^2$ as assigned and $w_i>0$. |
| [`universal_local_nash_decomposition`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge1$ and $2q\ge s_n+n$. There are $q$ summands $\psi_\nu^2\,d\phi_\nu\otimes d\phi_\nu$ with $\psi_\nu>0$. |

The first two results give local sufficient conditions for [Gromov's Question 75, p. 68](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68). The last two give local bounds related to [Questions 56–58, pp. 49–50](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=49). Minimality and global decomposition on an arbitrary manifold remain open here.

## Proof dependencies

The [squared-weight operator](lean/ConformalDecomposition/SquaredWeights.lean) is $\Phi(X)=\sum_r b_r\,dz_r\otimes dz_r$, for $X=(w,z)$. Suppose $D\Phi(X)V=h-\Phi(X)$ near $x$ and $X,Y,V$ are smooth there. Let $B,C,D$ bound all derivatives through order $k+1$ at $x$ of $X,Y,V-Y$ respectively, including order zero, with $C\le1$. Then `sqPhi_step_bound` bounds the residual $h-\Phi(X+Y)$ through order $k$ at $x$ by
$$
11d\,2^{3k}\max(B,1)^3(D+C^2).
$$

[`sqPhi_rescaleMap`](lean/ConformalDecomposition/WeightedOp.lean) gives $\Phi(w(r\,\cdot),r^{-1}z(r\,\cdot))(x)=\Phi(X)(rx)$ for $r\ne0$. [`orderZeroMachine` and `newton_boost_order_zero`](lean/ConformalDecomposition/OrderZeroFree.lean) use an invertible minor to construct a differential right inverse and raise the order of vanishing of the defect while preserving the two-jet.

The [quantitative Nash estimates](lean/ConformalDecomposition/QuantitativeNash.lean) are conditional. `compact_inversion_explicit` requires a right inverse, the compact support and regularity conditions, admissible jets, coefficient bounds and the stated smallness of the defect. For a smooth starting map with potentials vanishing at zero and inverse coefficients $D^{-p}N$ on $D\ne0$, `exact_flat_of_high_order_jet` requires vanishing of the defect through `rescaledOrder` and $|D|\ge c_0r^{d_0}$ on the rescaled jets throughout the closed radius-two ball for every $0<r\le r_0\le1$. For each positive tolerance some such scale gives a smooth correction within tolerance through order $k+1$, with the constant metric and admissible jets on the closed unit ball. `local_realization_of_flat_base` requires a flat positive-definite model with admissible jets and positive weights there. The four local theorems construct the needed data.

The [exponential-weight operator](lean/ConformalDecomposition/ExponentialWeights.lean) is separate. Its Taylor identity `exp2_taylor_eq` does not establish density or openness.

## Remaining questions

The choice $n=3,p=2$ gives $8<9$, outside the first theorem. [`ThreeDimTwoConformallyFlat`](lean/ConformalDecomposition/Statement.lean) is a separate target.

The two manifold openness statements are auxiliary proposals. A [rank obstruction](docs/manifold_openness_plan.md) gives a paper-level counterexample to the weighted density claim at $n=a=2,d=3$. The obstruction has not been checked in Lean. The conformal specialization remains open here.

## Verification

Run the following from the repository root. The eleven theorem roots below were checked against `propext`, `Classical.choice` and `Quot.sound`. The export passed Lean's paranoid and default kernels, `con-leche` and `con-ron`.

```sh
lake build +ConformalDecomposition.LocalRealization +ConformalDecomposition.ExponentialWeights
lake env lean --stdin -DwarningAsError=true <<'LEAN'
import ConformalDecomposition.LocalRealization
import ConformalDecomposition.ExponentialWeights
#print axioms ConformalDecomposition.universal_local_weighted_pullbacks
#print axioms ConformalDecomposition.universal_local_grouped_pullbacks
#print axioms ConformalDecomposition.universal_local_nash_decomposition
#print axioms ConformalDecomposition.universal_local_conformally_flat
#print axioms ConformalDecomposition.sqPhi_step_bound
#print axioms ConformalDecomposition.sqPhi_rescaleMap
#print axioms ConformalDecomposition.exp2_taylor_eq
#print axioms ConformalDecomposition.compact_inversion_explicit
#print axioms ConformalDecomposition.exact_flat_of_high_order_jet
#print axioms ConformalDecomposition.local_realization_of_flat_base
#print axioms ConformalDecomposition.newton_boost_order_zero
LEAN
```
