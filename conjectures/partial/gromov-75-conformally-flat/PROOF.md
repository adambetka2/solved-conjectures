# Gromov 75 · Conformal decompositions and weighted pullbacks

**Partial result.** Let $s_n=n(n+1)/2$. For every smooth symmetric matrix field on $\mathbb R^n$ and every point $x_0$ where it is positive definite, the following [statements](lean/ConformalDecomposition/Statement.lean) give decompositions on some open neighborhood $O$ of $x_0$. The functions defining each decomposition are smooth on $\mathbb R^n$. The equalities, strict positivity of the weights and any rank conditions are required on $O$.

| Lean theorem | Hypotheses and local conclusion |
|---|---|
| [`universal_local_conformally_flat`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge2$ and $p(n+1)\ge s_n+n$. There are $p$ summands $\psi_\nu^2(Df_\nu)^T Df_\nu$, each with $\psi_\nu>0$ and $\det Df_\nu\ne0$. |
| [`universal_local_grouped_pullbacks`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge1$ and prescribed $q_\nu\ge1$ with $\sum_\nu(q_\nu+1)\ge s_n+n$. The same formula holds with $f_\nu$ valued in $\mathbb R^{q_\nu}$, without a rank requirement. |
| [`universal_local_weighted_pullbacks`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge1$ and $a+d\ge s_n+n$. Assign each of the $d$ scalar potentials to a weight or to the unit coefficient, using all $a$ weights. Then $g=\sum_r b_r\,dz_r\otimes dz_r$ with $b_r=1$ or $b_r=w_{c(r)}^2$ as assigned and $w_i>0$. |
| [`universal_local_nash_decomposition`](lean/ConformalDecomposition/LocalRealization.lean) | $n\ge1$ and $2q\ge s_n+n$. There are $q$ summands $\psi_\nu^2\,d\phi_\nu\otimes d\phi_\nu$ with $\psi_\nu>0$. |

The first two results give local sufficient conditions for [Gromov's Question 75, p. 68](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68). The last two give local bounds related to [Questions 56–58, pp. 49–50](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=49). For Question 58, assigning a separate weight to each of $a$ potentials and leaving $b$ others unweighted gives the local condition $2a+b\ge s_n+n$. The general minimum and global decomposition on an arbitrary manifold remain open here.

The passage to a metric given only in a chart is a paper argument. Choose a smooth cutoff supported inside the chart and equal to one near the point. Multiply the coordinate matrix by the cutoff and extend by zero. The result is globally smooth and symmetric, and positivity at the point is unchanged. Intersect the neighborhood supplied by Lean with the region where the cutoff is identically one. This argument uses no compatibility between witnesses in different charts.

## Proof dependencies

The [squared-weight operator](lean/ConformalDecomposition/SquaredWeights.lean) is $\Phi(X)=\sum_r b_r\,dz_r\otimes dz_r$, for $X=(w,z)$. Suppose $D\Phi(X)V=h-\Phi(X)$ near $x$ and $X,Y,V$ are smooth there. Let $B,C,D$ bound all derivatives through order $k+1$ at $x$ of $X,Y,V-Y$ respectively, including order zero, with $C\le1$. Then `sqPhi_step_bound` bounds the residual $h-\Phi(X+Y)$ through order $k$ at $x$ by
$$
11d\,2^{3k}\max(B,1)^3(D+C^2).
$$

[`sqPhi_rescaleMap`](lean/ConformalDecomposition/WeightedOp.lean) gives $\Phi(w(r\,\cdot),r^{-1}z(r\,\cdot))(x)=\Phi(X)(rx)$ for $r\ne0$. [`orderZeroMachine` and `newton_boost_order_zero`](lean/ConformalDecomposition/OrderZeroFree.lean) use an invertible minor to construct a differential right inverse and raise the order of vanishing of the defect while preserving the two-jet.

The [quantitative Nash estimates](lean/ConformalDecomposition/QuantitativeNash.lean) are conditional. `compact_inversion_explicit` requires a right inverse, the compact support and regularity conditions, admissible jets, coefficient bounds and the stated smallness of the defect. For a smooth starting map with potentials vanishing at zero and inverse coefficients $D^{-p}N$ on $D\ne0$, `exact_flat_of_high_order_jet` requires vanishing of the defect through `rescaledOrder` and $|D|\ge c_0r^{d_0}$ on the rescaled jets throughout the closed radius-two ball for every $0<r\le r_0\le1$. For each positive tolerance some such scale gives a smooth correction within tolerance through order $k+1$, with the constant metric and admissible jets on the closed unit ball. `local_realization_of_flat_base` requires a flat positive-definite model with admissible jets and positive weights there. The four local theorems construct the needed data.

The [exponential-weight operator](lean/ConformalDecomposition/ExponentialWeights.lean) is separate. Its Taylor identity `exp2_taylor_eq` does not establish density or openness.

## Dimension three

[`three_dim_two_conformally_flat`](lean/ConformalDecomposition/ThreeDimConformal.lean) proves [`ThreeDimTwoConformallyFlat`](lean/ConformalDecomposition/Statement.lean). For every smooth symmetric matrix field on $\mathbb R^3$ positive definite at $x_0$, there is an open neighborhood of $x_0$ on which
$$
g=\psi_0^2(Df_0)^T Df_0+\psi_1^2(Df_1)^T Df_1.
$$
Both functions $\psi_i$ and both maps $f_i$ are smooth on $\mathbb R^3$. On the neighborhood $\psi_i>0$ and $\det Df_i\ne0$. For $n=3,p=2$ the general sufficient condition fails since $8<9$.

The [right inverse](lean/ConformalDecomposition/ThreeDimMachine.lean) `machine3D` uses six derivatives and coefficients $D^{-4}N$ on the domain where $D$ (defined by `D_3D`) is nonzero. `D_3D_rescaleMap` gives the scaling factor $r^{32}$. To construct a flat model in this domain, [`fit5_perturbed`](lean/ConformalDecomposition/ThreeDimJets.lean) preserves the metric coefficients of degree below five under a fourth- and fifth-order perturbation of the inputs. Both choices extend to the order required by `rescaledOrder 6 4 32`. `realize_maps_flat3D` realizes the finite jets by smooth maps.

At the common two-jet, [`base2jet_vals`](lean/ConformalDecomposition/ThreeDimBase.lean) gives the first three factors of $D$ as $4,-76800,57982058496000000$. The two choices agree through order three. [`pert_nc_jump`](lean/ConformalDecomposition/ThreeDimConformal.lean) computes a nonzero difference in the fourth factor `N_c3D`, so at least one choice has $D\ne0$. `three_dim_of_flat_jet` applies the rescaled inversion and local realization results to this choice.

### Why one summand cannot suffice in dimension three

This lower-bound argument is on paper. The [formal jet count](../gromov-75-weighted-pullbacks/lean/WeightedPullbacks/Proof.lean) `Wave3.Pullbacks.gromov75` applies to one arbitrary scalar coefficient and three potentials with the same coefficient. For a jet box with each derivative index below $k=31$, we have $2(1+3+1)3=30<k$ and $1+3<6=s_3$. Thus the image has empty interior, even allowing signed coefficients and singular Jacobians.

The jets whose constant term is positive definite form a nonempty open set. Pick one outside that image. For each symmetric entry take the polynomial with the prescribed derivatives, using coefficient $g_{ij,\alpha}/\alpha!$ on $x^\alpha$. This matrix is positive definite near zero. A one-summand decomposition there would put the chosen jet in the image by the [product rule for jets](../gromov-75-weighted-pullbacks/lean/WeightedPullbacks/Smooth.lean) (`prolongation`), taking the coefficient to be the square of the weight. This contradicts the choice of jet. Together with the local upper bound this gives the minimum two for arbitrary three-dimensional metric germs. The combined minimum statement has not been formalized.

## Global grouped pullbacks with extra summands

The following argument is on paper only. Suppose the neighborhoods of local realization admit a locally finite open refinement $(U_i)$ in $m$ colors, with sets of the same color pairwise disjoint. On a paracompact smooth manifold this gives a global grouped decomposition with $m$ copies of the local list of target dimensions, allowing zero weights. For example, on a compact manifold one can use a finite subcover with a separate color for every member.

Take a subordinate smooth partition of unity $(\rho_i)$ and set $\chi_i=\rho_i/(\sum_j\rho_j^2)^{1/2}$. Choose a smooth cutoff $\eta_i$ supported in $U_i$ and identically one near the support of $\rho_i$. For local data $(\psi_{i\nu}, f_{i\nu})$ and color $c$, extend the products by zero and put
$$
W_{c\nu}=\sum_{i\text{ of color }c}\chi_i\psi_{i\nu},
\qquad F_{c\nu}=\sum_{i\text{ of color }c}\eta_i f_{i\nu}.
$$
Local finiteness gives smooth fields. Wherever $W_{c\nu}$ is nonzero, only one patch of that color contributes and $dF_{c\nu}=df_{i\nu}$. Consequently the sum of the weighted pullbacks over colors and indices is $\sum_i\chi_i^2 g=g$. The individual summands can vanish, so this construction does not give a sum of globally positive definite conformally flat metrics or preserve the original number of groups.

## Remaining questions

The two manifold openness statements are auxiliary proposals. A [rank obstruction](docs/manifold_openness_plan.md) gives a paper-level counterexample to the weighted density claim at $n=a=2,d=3$. The obstruction has not been checked in Lean. The conformal specialization remains open here. Even generic openness would only give solvability near the metrics of the generic maps. A global existence proof would still have to reach the prescribed metric.

## Verification

Run the following from the repository root. The full repository check for this target is `sh scripts/verify.sh gromov-75` and includes all four replay checkers. The eighteen theorem roots use only `propext`, `Classical.choice` and `Quot.sound`. Both `con-leche` and `con-ron` accepted all 56,279 declarations in the full export in verified mode. The first eleven roots also passed Lean’s default and paranoid replay. The supplementary default replay on the full export was stopped under memory pressure.

```sh
lake build ConformalDecomposition
lake env lean --stdin -DwarningAsError=true <<'LEAN'
import ConformalDecomposition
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
#print axioms ConformalDecomposition.D_3D_rescaleMap
#print axioms ConformalDecomposition.fit5_perturbed
#print axioms ConformalDecomposition.realize_maps_flat3D
#print axioms ConformalDecomposition.base2jet_vals
#print axioms ConformalDecomposition.pert_nc_jump
#print axioms ConformalDecomposition.three_dim_of_flat_jet
#print axioms ConformalDecomposition.three_dim_two_conformally_flat
LEAN
```

To check the export using the same list of roots, run the following in a shell from the repository root.

```sh
(
  set -e
  set -- $(sed -n 's/^#print axioms //p' conjectures/partial/gromov-75-conformally-flat/PROOF.md)
  test "$#" -eq 18
  toolchain=$(lean --print-prefix)
  out=$(mktemp)
  trap 'rm -f -- "$out"' EXIT
  lake env "$toolchain/bin/leanexport" ConformalDecomposition -- "$@" > "$out"
  uv run --no-project scripts/audit.py export "$out" "$@"
  "$toolchain/bin/con-leche" --verified --jobs=3 "$out"
  "$toolchain/bin/con-ron" --verified --jobs=3 "$out"
)
```
