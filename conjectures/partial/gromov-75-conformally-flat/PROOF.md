# Conformally Flat Decompositions and Weighted Pullbacks (Gromov Question 75)

**Status:** Unchecked candidate / partial work in progress. None of the Lean modules below have been compiled or kernel-checked yet; the one-time upstream Lake build reached `[7272/7471]` before handoff. This directory is kept under `conjectures/partial/` until all modules compile with zero warnings, zero `sorry`, standard axioms only, and independent kernel verification.

## Problem and Scope

Primary source: M. Gromov, *Geometric, Algebraic, and Analytic Descendants of Nash Isometric Embedding Theorems* ([`nash-copy-Oct9.pdf`](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf), pp. 49–50, 68; Questions 56–58 and 75).

Write $s_n = n(n+1)/2 = \operatorname{symDim} n \, 2$. Building on the formal-jet and finite-box partial results in `conjectures/partial/gromov-75-weighted-pullbacks` and `conjectures/partial/gromov-58-mixed-nash-decomposition`, [Statement.lean](lean/ConformalDecomposition/Statement.lean) locks seven smooth realization and openness targets:

1. **`ThreeDimTwoConformallyFlat`**: Every smooth Riemannian metric $g$ on $\mathbb{R}^3$ decomposes on an open neighborhood $O \ni x_0$ as $g = g_0 + g_1$, where $g_0, g_1$ are smooth conformally flat metrics on $O$ ($g_\nu = \psi_\nu^2 f_\nu^* g_{\text{Euc}}$ with $\psi_\nu > 0$ and $\det(df_\nu) \ne 0$).
2. **`UniversalLocalConformallyFlat`**: For $n \ge 2$ and $p(n+1) \ge s_n + n$, every smooth Riemannian metric on $\mathbb{R}^n$ is locally the sum of $p$ smooth conformally flat metrics.
3. **`UniversalLocalWeightedPullbacks`**: For $n \ge 1$, `Used c`, and $a + d \ge s_n + n$, every smooth Riemannian metric on $\mathbb{R}^n$ is locally realized as $\sum_{r=1}^d w_{c(r)}^2 (dz_r)^2$ with smooth $w > 0$ and $z$.
4. **`UniversalLocalGroupedPullbacks`**: Grouped form $\sum_{\nu=1}^p \psi_\nu^2 f_\nu^* g_{\text{Euc}}$ for $\sum_\nu (q_\nu + 1) \ge s_n + n$, $q_\nu \ge 1$.
5. **`UniversalLocalNashDecomposition`**: Gromov Question 56 local form $\sum_{\nu=1}^q \psi_\nu^2 (d\varphi_\nu)^2$ for $2q \ge s_n + n$.
6. **`WeightedManifoldOpenness`**: For $n \ge 2$, `Used c`, $a + d > s_n$, $d > n$, and (`GroupMin c 2` or $a + d > s_n + 1$), strong-Whitney $C^\infty$ generic openness and infinitesimal inversion of the exponential weighted pullback map on any smooth $n$-manifold $M$.
7. **`ConformallyFlatManifoldOpenness`**: Specialization of `WeightedManifoldOpenness` to `conformalAssignment n p` for $n \ge 2$ and $p(n+1) > s_n$.

## What Is Drafted in Lean (Uncompiled)

All seven modules below are imported by [ConformalDecomposition.lean](lean/ConformalDecomposition.lean) and contain zero `sorry`, zero `admit`, and zero comments, but **have not yet been typechecked by Lean**:

| File | Drafted Content |
|---|---|
| [Statement.lean](lean/ConformalDecomposition/Statement.lean) | All 7 locked target statements and definitions (`Used`, `GroupMin`, `conformalAssignment`, `IsConformallyFlatOn`, `weightedPullbackMat`, `expWeightedMetric`, `expWeightedLinearized`, `StrongGenericManifold`, `WeightedInfinitesimal`, `WeightedLocallyOpen`). |
| [WeightedOp.lean](lean/ConformalDecomposition/WeightedOp.lean) | `NonlinearOp` instances `sqOp` and `expOp`, exact rescaling invariance `rescaleMap`, `exp2Quad`, and derivative bounds. |
| [QuantitativeNash.lean](lean/ConformalDecomposition/QuantitativeNash.lean) | Quantitative Nash–Moser inversion (`compact_inversion_explicit`, `rational_coeff_control`, `boxBump`, `taylor_vanishing_bound`, `rescaled_error_small`, `control_rescaleMap_uniform`), high-order jet smoothing (`exact_flat_of_high_order_jet`), and local realization from a flat base (`local_realization_of_flat_base`). |
| [OrderZeroFree.lean](lean/ConformalDecomposition/OrderZeroFree.lean) | Order-0 free right-inverse machine `orderZeroMachine`, `denom0_rescaleMap`, `newton_step_order_zero`, `newton_boost_order_zero`. |
| [LocalRealization.lean](lean/ConformalDecomposition/LocalRealization.lean) | Draft proofs of all four Theorem 3 targets (`universal_local_weighted_pullbacks`, `universal_local_conformally_flat`, `universal_local_grouped_pullbacks`, `universal_local_nash_decomposition`) via explicit degree-3 flat polynomials, order-0 Newton boost, and spectral block-Jacobian perturbation. |
| [ThreeDimMachine.lean](lean/ConformalDecomposition/ThreeDimMachine.lean) | Exact order-2 right-inverse machine `machine3D : GenMachine (sqOp c32) 6` (`k = 6, p = 4, d₀ = 32`) using jet-derivative combinators `totalDeriv` / `totalDerivOp` over `Gromov.Rate`, with polynomial denominator `D_3D` depending only on the 4-jet (`D_3D4`) and exact Lie-derivative variation formula `lie_variation_formula`. |
| [ThreeDimConformal.lean](lean/ConformalDecomposition/ThreeDimConformal.lean) | Draft proof of `three_dim_two_conformally_flat : ThreeDimTwoConformallyFlat`, including the explicit base 2-jet `(U3D, B3D)`, flat-5-jet integer perturbation `(dW3D, dZ3D)`, prolongation bridge `realize_maps_flat3D` from `WeightedPullbacks`, exact nonvanishing jump `pert_nc_jump` (`N_c3D` jump `= 1089261790808475313373184000000000000`), and Nash–Moser realization. |

## What Remains to Finish

1. **Complete upstream Lake cache & compile Modules 1–7**:
   ```bash
   lake build ConformalDecomposition
   ```
   Fix any Lean 4 / Mathlib API mismatches in the 7 drafted modules and verify each with `lake env lean -DwarningAsError=true`.
2. **Implement Theorem 1 (`WeightedManifoldOpenness` and `ConformallyFlatManifoldOpenness`)**:
   See [docs/manifold_openness_plan.md](docs/manifold_openness_plan.md) for the full mathematical architecture covering `GroupedSeed.lean`, `SubspaceAxis.lean`, `AllPoints.lean`, and `ManifoldOpen.lean`.
3. **Full verification, promotion, and audit**:
   - Add `Audit.lean` checking all 7 locked statements and axioms (`[propext, Classical.choice, Quot.sound]`).
   - Run `python3 scripts/audit.py axioms`, `lake env leanexport`, `python3 scripts/audit.py export`, `lake env leanchecker-paranoid --from-export`, `lake env con-leche`, `lake env con-ron`, and independent quantifier-by-quantifier statement audit.
   - Only after all 7 theorems pass full verification: move to `conjectures/solved/gromov-75-conformally-flat/`, update `lakefile.toml`, `lean/All.lean`, and root `README.md`.
