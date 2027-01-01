# Weighted manifold openness and an obstruction to density

The two [manifold predicates](../lean/ConformalDecomposition/Statement.lean) are auxiliary proposals. The first faces the obstruction below. The second remains open in this development.

- `WeightedManifoldOpenness` (`2 ≤ n`, `Used c`, `symDim n 2 < a + d`, `n < d`, `GroupMin c 2 ∨ symDim n 2 + 1 < a + d`)
- `ConformallyFlatManifoldOpenness` (`2 ≤ n`, `symDim n 2 < p * (n + 1)`)

## A stable failure of immersion

This is a mathematical counterexample to the proposed weighted density claim, pending Lean verification. Take $M=\mathbb R^2$, $n=a=2$, $d=3$ and $c=(0,0,1)$, with both weights used. Here $n<d$ and $s_2+1=4<5=a+d$. Thus the second disjunct in `WeightedManifoldOpenness` holds.

Write $X=(w,z)$. If $dz_x(v)=0$ for a nonzero tangent vector $v$, then every term of `expWeightedLinearized` vanishes on $(v,v)$ at $x$, for every variation $Y$. The Euclidean metric has positive value there. Consequently `WeightedInfinitesimal` forces the potential map $z$ of each member of $U$ to be an immersion everywhere.

Choose constant weights and $z(u,v)=(u,v^2,uv)$. Its two Jacobian minors involving the first row form the invertible linear map $A(u,v)=(2v,u)$. For any sufficiently $C^1$-close potential on the closed unit disk, the corresponding pair $F$ of minors satisfies
$$
\sup_{\|y\|\le1}\|A^{-1}(Ay-F(y))\|<1
$$
by continuity of the minors, and the first row stays nonzero. The map $y\mapsto y-A^{-1}F(y)$ sends the closed disk into itself. Brouwer's fixed point theorem gives a point where both minors vanish. The nonzero first row forces rank one there. A `Window` of order one with this disk in the identity chart and empty remaining compact sets imposes the required closeness. The density clause in `StrongGenericManifold` therefore fails.

This example concerns a group of size one. It does not settle the conformal specialization or obstruct the local decompositions in [PROOF.md](../PROOF.md). The proposed argument below is retained to locate the failed implication. Its all-points step would have to rule out exactly this persistent rank loss.

## Proposed construction

The planned module structure is four modules under `ConformalDecomposition/`:

1. `GroupedSeed.lean`
2. `SubspaceAxis.lean`
3. `AllPoints.lean`
4. `ManifoldOpen.lean`

## 1. Polynomial Adjoint System (`GroupedSeed.lean`)

In `expWeightedLinearized c X Y`, apply the invertible diagonal rescaling on the variation $Y = (V, W)$:
$$V_{a_0} = -\tfrac{1}{2} e^{-2\varphi_{a_0}} \widetilde{V}_{a_0}, \qquad W_r = e^{-2\varphi_{c(r)}} \widetilde{W}_r \quad (e^{-2\varphi_{\text{none}}} := 1).$$
Using $e^{2\varphi_{c(r)}} \partial_j W_r = \partial_j \widetilde{W}_r - \alpha_r(j)\widetilde{W}_r$ with $\alpha_r(j) = 2\partial_j \varphi_{c(r)}$ (or $0$ when $c(r) = \text{none}$), all exponentials and all $0$-jet variables drop out completely.

In `HigherOrderPDE.Engine.Bridge`, define `F_W c : Fin (a + d) → RowT n (a + d) (SymSlot n)` by:
- Weight row `Fin.castAdd d a₀` (order 0 in `valueRowT`):
  $$F_{W,\text{wt}}(c, a_0) = \sum_{t : \operatorname{SymSlot} n} \left(\sum_{c(r) = \text{some } a_0} U_r(t.1) U_r(t.2)\right) e_t.$$
- Potential row `Fin.natAdd a r` (order 1 in `valueRowT`):
  $$F_{W,\text{pot}}(c, r) = \sum_{t : \operatorname{SymSlot} n} \Big( \operatorname{nextT}_{t.2}(U_r(t.1) e_t) + \operatorname{nextT}_{t.1}(U_r(t.2) e_t) + \big(U_r(t.1)\alpha_r(t.2) + U_r(t.2)\alpha_r(t.1)\big) e_t \Big).$$

Let `idealW c := idealT (F_W c)`.

### Direct `FractionRing` proof of `weighted_seed : ∃ b ∈ idealW c, b ≠ 0`

Work over $K = \operatorname{Frac}(\operatorname{RingX} n (a+d))$ on the degree simplex $\operatorname{Simplex} n k = \{\alpha \in \operatorname{MI} n \mid \deg \alpha \le k\}$ with $k = s_n n$, where
$$s_n \binom{k + 1 + n}{n} < (a + d) \binom{k + n}{n}.$$
Assume for contradiction `idealW c = 0`. Then the linear map $M_1$ evaluating `wordNextA 1 α (F_W c s)` on $\operatorname{SymSlot} n \times \operatorname{Simplex} n (k+1) \to K$ has a kernel vector $e_0$ with nonzero $0$-jet matrix $E_0$.

1. Choose an invertible real shear $A \in \{I, I - E_{lm}\}$ (`A * Ainv = 1`) so that $(A_{\text{inv}} E_0 A_{\text{inv}}^T)_{ll} \ne 0$, giving $q_{\text{val}} = 2 e_A(l, l, 0) \ne 0$.
2. Because `Simplex n k` is $\operatorname{GL}(n, \mathbb{R})$-invariant, $e_0 \in \ker M_A$. Conjugating `MvPolynomial.pderiv` by the algebra equivalence `coordChange A : RingX ≃ₐ[ℝ] RingX` (`X (s, γ) ↦ varA A s γ`) and extending via `Gromov.Extension.extend` yields exact $A$-jet pulse derivations $\delta_{s, \mu}$ on $K$.
3. Differentiating $M_A e_0 = 0$ with $\delta$ puts $(\delta M_A) e_0 = -M_A(\delta e_0) \in \operatorname{im}_K(M_A)$ directly (without needing `Pencil` or `MaxColumns`).
4. Assign effective multi-indices $\operatorname{eff}(\text{castAdd } a_0, \alpha) = \alpha + e_l$ and $\operatorname{eff}(\text{natAdd } r, \alpha) = \alpha + 2 e_l$, ordered by `priority l μ = (deg μ, μ l)`.
   - Let $v_r = 2 \sum_p Z_A(r, e_p) e_A(p, l, 0)$ and $I_{\text{bad}} = \{a_0 \mid \forall r, c(r) = \text{some } a_0 \implies v_r = 0\}$. Since $e_A(\cdot, l, 0) \ne 0$ and `Used c` gives independent $Z_A$ vectors, $|I_{\text{bad}}| < n \le s_n$, so $\{Q_g\}_{g \in I_{\text{bad}}}$ are linearly independent over $K$.
   - At each maximal-priority $\mu$, hit all rows with $\operatorname{eff} = \mu$ without disturbing lower-priority rows:
     1. Use a pulse of $g$ in the dual $A$-basis at $\mu - e_l$ to hit all weight rows $a_0 \in I_{\text{bad}}$.
     2. Use $\delta Z_r$ at $\mu$ to hit all unweighted potential rows and all potential rows in $I_{\text{bad}}$ (which have $v_r = 0$, leaving weight rows in $I_{\text{bad}}$ untouched).
     3. For each $a_0 \notin I_{\text{bad}}$, combine $\delta \varphi_{a_0}$ at $\mu - e_l$ and $\delta Z_r$ at $\mu$ ($c(r) = \text{some } a_0$): the $(m+1)\times(m+1)$ block has explicit inverse using $q_{\text{val}} \ne 0$ and $\sum_{c(r) = \text{some } a_0} v_r^2 \ne 0$ (via `fracX_sum_sq_eq_zero_iff` in the formally real field $K$).
   - This proves $M_A$ is surjective, contradicting the simplex dimension gap.

## 2. Subspace Axis & Omission (`SubspaceAxis.lean`)

Given a minimal prime $P \in (\operatorname{idealW} c).\operatorname{minimalPrimes}$ with `Omit p B`, $|B| \le n$:

1. **0-jet independence**: No $0$-jet variable appears in `F_W c`, so `pderiv (s, 0)` preserves `idealW c` and hence $P$ (`minimal_stable`). Thus `α = 0` is impossible.
2. **`omit_over_oneJets` with sharp rank-defect budget**:
   - Let $T_1 \subseteq U_1$ be a maximal $p$-independent subset of $1$-jets containing $S_1 = U_1 \setminus B$, write $T_1 = S_1 \cup M$ ($M \subseteq B_1$), and set $B_{\text{dep}} = B_1 \setminus M$.
   - Every $b \in B_{\text{dep}}$ is algebraic over $T_1$, so any derivation killing $T_1$ fixes all $1$-jets (`Fixed p 1 δ`).
   - Letting $r = \operatorname{rank}_F(U)$ ($1 \le r \le n$), expressing the $(n-r)\times(d-r)$ block rationally in the $r$ pivot rows and columns gives $|T_1 \cap U| \le r(n+d-r)$, hence $|B_{\text{dep}}| \ge (n-r)(d-r)$.
   - Restricting $\operatorname{span}\{D_s \mid s \in U_2 \setminus B\}$ to the kernel of evaluation on $M$ yields a $2$-jet error set $E \subseteq U_2$ of size $|E| \le |B_2| + |M| \le n - |B_{\text{dep}}| \le r - (n-r)^2$ such that all $2$-jets outside $E$ vary freely with `Fixed p 1 δ`.
3. **Subspace generalization of `rank_alternative` / `rank_alternative_slack`**:
   Replace coordinate subspaces `Within S` from `HigherOrderPDE.MongeAmpere.AllPoints` / `HigherOrderPDE.HigherIsometric.Axis.Rank` with arbitrary $F$-subspaces $V_i$ defined by $1$-jet equations (invariant under `Fixed p 1 δ`).
   For $\xi \in \mathbb{R}^n \setminus \{0\}$, set $S_\xi = \{e \in \operatorname{Sym}^2(F^n) \mid e \cdot \xi \in (\operatorname{im} U)^\perp\}$ ($\dim S_\xi = s_n - r$) and $V_\xi = \{e \in S_\xi \mid \forall i, Q_i \cdot e = 0\}$.
   - Analyze the codimension cost of dropping $q(\xi) = \operatorname{rank}(Q_i|_{S_\xi})$ using $T_1$-derivations on dependent groups $g \notin I_0$, trading off $|B_{\text{dep}}|$ against the $2$-jet error budget $|E| \le n - |B_{\text{dep}}|$ under `GroupMin c 2 ∨ symDim n 2 + 1 < a + d`.
   - Note: check carefully the edge case where a dependent group $g$ has entries in $B_{\text{dep}}$ set to $0$ (forcing $Q_g|_{F_g} \in \operatorname{span}(I_0|_{F_g})$ on the complementary coordinates $F_g$) vs generic directions $\xi \in \mathbb{R}^n \setminus \{0\}$ rather than only coordinate axes.

## 3. All-Points Avoidance & Certificate (`AllPoints.lean`)

1. **`α ≥ 2` elimination**: Using `movement_on_component` (`Fixed p 2 δ`, varying $\nabla f$ arbitrarily), stack the $a$ weight rows $Q_i$, the $d - r$ order-0 $\ker(U)$ Hessian rows $B_k(t) = \sum_m v_{k,m}(2 H_m(t) + U_m(t.1)\alpha_m(t.2) + U_m(t.2)\alpha_m(t.1))$, and the gradient rows $U_m \odot \nabla f$. Apply `leading_minor` + `separate_component` + `sat` + `eliminate` + `annihilator_le` (mirroring `HigherOrderPDE/MongeAmpere/AllPoints.lean`).
2. **`α = 1` elimination**: Here `FreeAt p 2` holds.
   - If `p (pderiv (castAdd d i₀, unitMI j₀) f) ≠ 0` for some weight $i_0$, weight $2$-jets do not appear in $Q_i, B_k, U_m$, so varying weight $2$-jets moves $\nabla f$ arbitrarily while fixing all $Q_i, B_k, U_m$, reducing directly to the `α ≥ 2` elimination.
   - Otherwise $f$ depends only on potential $1$-jets; adapt `Gromov/Curved/LowOrder.lean` + `NullTest.lean` (`detects`, `polarized`, `rank_test`, `hessian_freedom`) at $g = \nabla f \ne 0$.
3. Apply `Gromov.Curved.Poly.certificate_of` to obtain `b ∈ idealW c`, `S`, `G` with `Cover S G b`.
4. Build `expMachineOfPlan : GenMachine (expOp c) k` by composing `Bridge.recipeT A b k slotMat` with the smooth diagonal rescaling `diagScale (X x)` (using $-\frac{1}{2}e^{-2\varphi_{a_0}}$ on weights and $e^{-2\varphi_{c(r)}}$ on potentials).

## 4. Gap in global manifold patching

The proposed last step was to adapt `Gromov.Patching` (`Gromov/Place.lean`, `Gromov/Round.lean`, `Gromov/Rounds.lean`, `Gromov/Joint.lean` — ~200 lines total) from `metric` / `phi` / `localized` to `expWeightedMetric c` / `expOp c` / `HigherOrderPDE.Engine.localized_gen` using `expMachineOfPlan`, and combine with `Gromov.Curved.Poly.strong_dense` and `Cover.strong_open` to prove `WeightedManifoldOpenness` and deduce `ConformallyFlatManifoldOpenness` (`GroupMin (conformalAssignment n p) 2` holds for all $n \ge 2$, and $n < p n$ whenever $s_n < p(n+1)$).

The density prerequisite fails for the general assignment above. A proof for conformal groups would need an independent argument for that assignment class.
