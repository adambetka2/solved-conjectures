# Higher-order isometric immersions and intrinsic quotient fundamental forms (Gromov questions 73–74)

[Gromov, questions 73–74, pp. 66–67](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) (*Geometric, Algebraic, and Analytic Descendants of Nash Isometric Embedding Theorems*, Bull. Amer. Math. Soc. (N.S.) **54** (2017), no. 2, 173–245) asks for the target dimension and flexibility of maps inducing prescribed higher-order metric data and intrinsic graded-quotient fundamental forms. Here we establish, for **every** order $m \ge 1$ and **every** source dimension $n \ge 1$, the sharp differential-inversion threshold, all-points compactly supported openness on $\mathbb{R}^n$, and periodic openness on the flat torus $T^n = \mathbb{R}^n / \mathbb{Z}^n$ for both the fixed-coordinate operator $\Psi_m$ and the intrinsic orthogonal-quotient fundamental form operator $\Omega_m$.

This directory records a complete Lean 4 formalization of the $C^\infty$ Euclidean and flat-torus theorems below. Relative to Gromov's full questions 73–74, general curved manifolds, large-data global existence, and finite-regularity ($C^{r_k}$) versions remain open; see [Scope and what is not proved](#scope-and-what-is-not-proved).

## Operators and sharp threshold

For integers $n \ge 1$ and $m \ge 1$, write $s_{n,d} = \binom{n+d-1}{d}$ for the dimension of symmetric $d$-tensors on $\mathbb{R}^n$, and define the $m$-th order threshold
$$Q(n, m) = \sum_{j=1}^m s_{n, 2j} = \sum_{j=1}^m \binom{n + 2j - 1}{2j}.$$
Let $\mathrm{TargetM}(n, m) = \bigoplus_{j=1}^m \mathrm{Sym}^{2j}(\mathbb{R}^n)^*$ denote the space of $m$-tuples of symmetric $2j$-tensors on $\mathbb{R}^n$, of total real dimension $Q(n, m)$.

For a smooth map $f \colon \mathbb{R}^n \to \mathbb{R}^q$:

1. **Fixed-coordinate $m$-th order metric operator $\Psi_m$**: for each $j \in \{1, \dots, m\}$ and symmetric $2j$-index $t \in \mathrm{Sym}^{2j}(\{1, \dots, n\})$,
   $$\Psi_m(f)(x)_{(j, t)} = \frac{1}{(2j)!} \sum_{\sigma \in S_{2j}} \left\langle \partial_{t_{\sigma(1)} \cdots t_{\sigma(j)}} f(x),\; \partial_{t_{\sigma(j+1)} \cdots t_{\sigma(2j)}} f(x) \right\rangle.$$
   Its linearization $D\Psi_m(f)[u]$ (`linPsiM`) is the corresponding bilinear symmetrized sum.
2. **Osculating freeness and intrinsic orthogonal-quotient operator $\Omega_m$**: for $k \ge 0$, let $\mathrm{Osc}_k f(x) = \mathrm{span}\{\partial^\alpha f(x) : 1 \le |\alpha| \le k\} \subseteq \mathbb{R}^q$, and let $P_k(x) \colon \mathbb{R}^q \to \mathrm{Osc}_k f(x)$ be the orthogonal projection (with $P_0 = 0$). A map $f$ is **$k$-free** at $x$ (`OsculatingFree k f x`) if the partial derivative vectors $\{\partial^\alpha f(x) : 1 \le |\alpha| \le k\}$ are linearly independent over $\mathbb{R}$. Set
   $$\Omega_m(f)(x)_{(j, t)} = \frac{1}{(2j)!} \sum_{\sigma \in S_{2j}} \left\langle (I - P_{j-1}(x))\partial_{t_{\sigma(1)} \cdots t_{\sigma(j)}} f(x),\; (I - P_{j-1}(x))\partial_{t_{\sigma(j+1)} \cdots t_{\sigma(2j)}} f(x) \right\rangle.$$
   This is Gromov's graded-quotient pushforward metric $G^\circ = \mathrm{sym}^\oplus (D^{[m]} f)^*(H)$ (p. 67): $j = 1$ gives the induced metric $g$, $j = 2$ gives $\mathrm{Sym}\,\langle \mathrm{II}, \mathrm{II}\rangle$ from the normal second fundamental form, $j = 3$ gives the symmetrized squared normal third fundamental form, and so on through order $m$.

An operator $\Phi \colon C^\infty(\mathbb{R}^n, \mathbb{R}^q) \to C^\infty(\mathbb{R}^n, \mathrm{TargetM}(n, m))$ is **uniformly compactly open** at $Y$ for compact $K \subset \operatorname{int} L$ (`UniformCompactOpen`) if for every $k \in \mathbb{N}$ and $r > 0$ there exist $s \in \mathbb{N}$ and $\varepsilon > 0$ such that for every map $X$ smooth on a neighborhood of $L$ with $\|X - Y\|_{C^s(L)} \le \varepsilon$ and every smooth $e \colon \mathbb{R}^n \to \mathrm{TargetM}(n, m)$ vanishing outside $K$ with $\|e\|_{C^s} \le \varepsilon$, there exists a smooth $u \colon \mathbb{R}^n \to \mathbb{R}^q$ vanishing outside $L$ with $\|u\|_{C^k} \le r$ and $\Phi(X + u) = \Phi(X) + e$. A set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ is **strong-generic** (`StrongGeneric`) if it is open and dense in the strong Whitney $C^\infty$ topology. A map is **periodic** (`PeriodicMap`) if it is smooth and $\mathbb{Z}^n$-periodic (a smooth map on $T^n = \mathbb{R}^n / \mathbb{Z}^n$).

## Verified theorems

All six locked target statements are defined in [Statement.lean](lean/HigherMetrics/Statement.lean) and verified with zero `sorry` and only the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Exact quadraticity of $\Psi_m$** — [`HigherMetrics.psiM_exact_quadratic`](lean/HigherMetrics/Quadratic.lean#L134) (`TargetPsiMQuadratic`).
   For all $n, q, m \in \mathbb{N}$ and all smooth $f, u \colon \mathbb{R}^n \to \mathbb{R}^q$,
   $$\Psi_m(f + u) = \Psi_m(f) + D\Psi_m(f)[u] + \Psi_m(u).$$

2. **Sharp lower bound for $D\Psi_m$** — [`HigherMetrics.psiM_no_right_inverse_le_threshold`](lean/HigherMetrics/LowerBound.lean#L193) (`TargetPsiMLowerBound`).
   For all $n \ge 1$, $m \ge 1$, $q \le Q(n, m)$, every nonempty open chart $O \subseteq \mathbb{R}^n$ with basepoint $p \in O$, and every smooth map $X \colon O \to \mathbb{R}^q$, the linearization $D\Psi_m(X)$ has no linear differential right inverse $R$ with smooth coefficients on $O$.

3. **Sharp lower bound for $D\Omega_m$** — [`HigherMetrics.omegaM_no_right_inverse_le_threshold`](lean/HigherMetrics/QuotientTransfer.lean#L201) (`TargetOmegaMLowerBound`).
   For all $n \ge 1$, $m \ge 1$, $q \le Q(n, m)$, every nonempty open chart $O \subseteq \mathbb{R}^n$ with basepoint $p \in O$, and every smooth map $X \colon O \to \mathbb{R}^q$ that is $(m - 1)$-free at every point of $O$, the Gateaux linearization $D\Omega_m(X)$ has no linear differential right inverse $R$ with smooth coefficients on $O$. In particular, for $m = 2$ this resolves the $\Omega_2$ right-inverse lower bound noted as open in [gromov-higher-order-pde](../gromov-higher-order-pde/PROOF.md).

4. **All-points openness and universal differential right inverse for $\Psi_m$** — [`HigherMetrics.psiM_all_points_openness`](lean/HigherMetrics/AllPoints.lean#L301) (`TargetPsiMAllPointsOpen`).
   For all $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$, there exist a finite jet order $d$, a single smooth differential right inverse $M$ (`DiffRule`) on an open jet domain $M.\mathrm{domain}$, and a strong-generic set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ such that every $X \in \mathcal{U}$ is $m$-free at every point of $\mathbb{R}^n$, satisfies $j^d X(x) \in M.\mathrm{domain}$ for all $x \in \mathbb{R}^n$, obeys $D\Psi_m(X)[M(j^d X, j^d h)] = h$ for every smooth $h \colon \mathbb{R}^n \to \mathrm{TargetM}(n, m)$, and has $\Psi_m$ uniformly compactly open at $X$ for all compact $K \subset \operatorname{int} L \subset \mathbb{R}^n$.

5. **All-points openness for intrinsic quotient forms $\Omega_m$** — [`HigherMetrics.omegaM_all_points_openness`](lean/HigherMetrics/QuotientTransfer.lean#L899) (`TargetOmegaMAllPointsOpen`).
   For all $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$, there exists a strong-generic set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ of everywhere $m$-free maps such that $\Omega_m$ is uniformly compactly open at every $X \in \mathcal{U}$ for all compact $K \subset \operatorname{int} L \subset \mathbb{R}^n$.

6. **Periodic openness for $\Psi_m$ and $\Omega_m$ on the flat torus $T^n$** — [`HigherMetrics.higher_periodic_openness`](lean/HigherMetrics/Periodic.lean#L293) (`TargetPeriodicOpen`).
   For all $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$, there exists a set $\mathcal{U}_{\mathrm{per}}$ of periodic maps $\mathbb{R}^n \to \mathbb{R}^q$, open and dense among periodic maps in the $C^\infty$ topology, such that every $Y \in \mathcal{U}_{\mathrm{per}}$ is everywhere $m$-free and both $\Psi_m$ and $\Omega_m$ are locally open on periodic maps and periodic target fields near $Y$: for every $k \in \mathbb{N}$ and $r > 0$ there exist $s \in \mathbb{N}$ and $\varepsilon > 0$ such that whenever $X$ and $e$ are periodic with $\|X - Y\|_{C^s} \le \varepsilon$ and $\|e\|_{C^s} \le \varepsilon$, there exists a periodic $u$ with $\|u\|_{C^k} \le r$ solving $\Psi_m(X + u) = \Psi_m(X) + e$ (and similarly for $\Omega_m$).

## Proof

**Step 1. Quadraticity and Spencer counting for $\Psi_m$.** Expanding $\Psi_m(f + u)$ termwise by linearity of `iteratedFDeriv` and permutation symmetry yields $\Psi_m(f + u) = \Psi_m(f) + D\Psi_m(f)[u] + \Psi_m(u)$ identically (`psiM_exact_quadratic`). Because $D\Psi_m(X)$ is a homogeneous linear differential operator with no zeroth-order terms, $q$ unknowns, and $|\mathrm{SlotM}(n, m)| = Q(n, m)$ target components, applying the jet-dimension counting bound `chart_spencer_lower_bound` from [HigherOrderPDE](../gromov-higher-order-pde/PROOF.md) rules out any smooth-coefficient linear differential right inverse whenever $q \le Q(n, m)$ (`psiM_no_right_inverse_le_threshold`).

**Step 2. Formal adjoint, grouped Leibniz expansion, and polynomial elimination.** The formal adjoint $F_r$ of $D\Psi_m$ is written in universal differential-ring coordinates (`adjT_F_PsiM`), so any element $b$ of its multiplier ideal $I_{\Psi_m} = \mathrm{idealPsiM}\, m\, n\, q$ yields a smooth differential right inverse on $\{b \ne 0\}$ (`psiM_machine_of_multiplier`). Expanding $F_r$ by the Leibniz rule collects terms by derivative order of $X_r$:
$$F_r = \sum_{d=1}^{2m} \langle X(r, \cdot)_d,\, A_d \rangle, \qquad \tilde{A}_d = \frac{1}{d!} A_d = \sum_{j=1}^m \binom{j}{2j - d} D^{2j - d} \tilde{E}_j$$
(`grouped_F_PsiM`). Forming the generating polynomial $G(x) = \sum_{j=1}^m \tilde{E}_j (x(x+D))^j$, invariance under $x \mapsto -x - D$ links the top $m$ coefficient blocks to the lower ones. Proving by an $N$-fold derivative, symmetry, and degree-bound argument that the $k \times k$ binomial matrix $\binom{m + 1 - k + i}{2i + 1 - r}$ is nonsingular for every $1 \le k \le m$ (`elimMat_det_ne_zero`, `elimCoeff_binom`) yields $m$ exact triangular divergence identities expressing $D^k \tilde{A}_{2m+1-k}$ as a linear combination of $D^r \tilde{A}_{2m+1-2k+r}$ for $0 \le r < k$ (`div_ident_tildeA`).

**Step 3. Universal seed for $q > Q(n, m)$.** For any density $e$ whose value at $0$ is nonzero, select the highest active order $j \in \{1, \dots, m\}$ and lexicographically maximal $t \in \mathrm{Sym}^{2j}$; evaluating the reverse map at multi-index $\beta + t$ annihilates all lower orders $j' < j$ and all strictly lower derivatives of $e$, giving triangular surjectivity (`revPsiM_rank_ge`, `A_PsiM_rank_ge`). Since $q > Q(n, m)$ (`psiM_codim_gap`), `PolyPencil` produces a nonzero universal multiplier $b \in I_{\Psi_m}$ for every $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$ (`psiM_universal_seed`).

**Step 4. Coordinate-axis exclusion and general $k$-th symbol descent.** To upgrade from openness at one point to openness at all points simultaneously, we prove that $I_{\Psi_m}$ avoids every set $B$ of at most $n$ jet coordinates (`psiM_avoids_small_sets`). For $m = 1$, `idealPsiM 1 n q` agrees directly with the classical first-order metric ideal (`psiM_avoids_one`). For $m \ge 2$, we prove by induction on $k$ a general $k$-th symbol descent identity in any differential submodule and combine it with the $m$ divergence identities of Step 2 (`separationM`), zero-jet independence (`independent_zeroJet_psiM`), high-jet movement (`movement_on_component_anyM`), and the coordinate-axis rank alternative (`frozen_axisM`, `moving_minorM`, `exclusionM`) to establish `psiM_avoids_ge_two`. Notably, `movement_on_component_anyM` needs only zero-jet independence ($1 \le a$) rather than higher-jet independence (which can fail for $n = 2, m \ge 4$).

**Step 5. Simultaneous $m$-freeness and all-points openness for $\Psi_m$.** The number of distinct positive-order derivatives up to order $m$ satisfies $N(n, m) + n \le Q(n, m) + 1 \le q$ for all $n, m \ge 1$. Hence the ideal $I_{\mathrm{free}}(m, n, q)$ generated by $N(n, m) \times N(n, m)$ minors of the $m$-jet matrix avoids every set of at most $n$ coordinates (`idealFree_avoids_small_sets`). Since avoidance is closed under ideal products (`prod_ideal_avoids`), applying `Gromov.Curved.Poly.certificate_of` to $I_{\Psi_m} \cdot I_{\mathrm{free}}$ produces a single regular cover certifying both $D\Psi_m$-invertibility and $m$-freeness everywhere on a strong-generic set $\mathcal{U}$ (`psiM_cover_with_free`, `psiM_machine_with_free`). Applying the compactly supported Nash–Moser engine from `HigherOrderPDE.Engine.GeneralizedNash` yields `psiM_all_points_openness`.

**Step 6. Constructive Gram reconstruction and strictly lower-triangular transfer to $\Omega_m$.** Every mixed inner product $\langle \partial^a f, \partial^b f \rangle$ ($1 \le |a|, |b| \le m$) is expressed explicitly as a constant-coefficient linear differential operator in $\Psi_1(f), \dots, \Psi_{\lfloor(|a|+|b|)/2\rfloor}(f)$ by inducting on $|a| + |b|$ and moving single derivatives across the inner product via the product rule (`reconMixed_spec`). Substituting these operators into the Gram–Schmidt / orthogonal-projection formula expresses $\Omega_m(f)_j = \Psi_m(f)_j - \mathcal{C}_j(j^{2j-2}\Psi_{< j}(f))$ as a smooth rational differential function of strictly lower-order $\Psi$-components wherever $f$ is $(j-1)$-free (`gsCorr_spec`, `omegaCorr_chart`, `omegaCorr_euclid`).
- **Lower bound for $D\Omega_m$**: Differentiating the triangular identity along $X + \tau U$ gives $D\Omega_m(X) = (I - L) \circ D\Psi_m(X)$ where $L$ is a strictly lower-triangular smooth differential operator. Thus $I - L$ has an explicit finite-order smooth differential inverse $\sum_{r=0}^{m-1} L^r$, so any smooth differential right inverse of $D\Omega_m(X)$ composes with $(I - L)$ to give a smooth differential right inverse of $D\Psi_m(X)$, contradicting Step 1 (`omegaM_no_right_inverse_le_threshold`).
- **All-points openness of $\Omega_m$**: Given a compactly supported perturbation $e$ of $\Omega_m(X)$, solving recursively by stages $j = 0, \dots, m - 1$ builds a compactly supported perturbation $\tilde{e}$ of $\Psi_m(X)$ with uniform compact $C^s$-estimates (`eStage_compact_step`) such that $\Psi_m(X + u) = \Psi_m(X) + \tilde{e}$ implies $\Omega_m(X + u) = \Omega_m(X) + e$ (`omegaM_transfer`). Combining with Step 5 gives `omegaM_all_points_openness`.

**Step 7. Periodic openness on the flat torus $T^n$.** Let $\mathcal{U}_{\mathrm{per}}$ be the set of $\mathbb{Z}^n$-periodic maps whose $d$-jets lie everywhere in the open domain $S.\mathrm{domain}$ from Step 5. Openness and $C^\infty$-density of $\mathcal{U}_{\mathrm{per}}$ among periodic maps follow from `PeriodicMetrics.Density` ([gromov-73-periodic-higher-metrics](../gromov-73-periodic-higher-metrics/PROOF.md)). Because $\Psi_m$ is local and translation-invariant, cutting off a periodic target perturbation $e$ on a finite cover of $[0, 1]^n$, solving locally via Step 5, periodizing, and iterating successively over the cover solves $\Psi_m(X + u) = \Psi_m(X) + e$ periodically (`periodicOpen_psiM_of_uniform`). Because the stage-wise triangular map $e \mapsto \tilde{e}$ of Step 6 commutes with $\mathbb{Z}^n$-translations and preserves smoothness and uniform $C^s$-bounds over $[0, 1]^n$, the periodic $\Psi_m$-solver immediately transfers to $\Omega_m$ (`periodicOpen_omegaM_of_psiM`), proving `higher_periodic_openness`. $\qquad\blacksquare$

## Scope and what is not proved

- **Local vs. global**: Theorems 4–6 prove local openness near generic smooth maps. Global realization of arbitrary large metric tuples $(g, H_2, \dots, H_m)$ is not proved.
- **Source and target geometry**: Theorems 1–6 are stated for $\mathbb{R}^n$ and the flat torus $T^n = \mathbb{R}^n/\mathbb{Z}^n$ into Euclidean space $\mathbb{R}^q$. General curved source manifolds and non-Euclidean targets are not addressed here.
- **Regularity**: All theorems are in the $C^\infty$ category; Gromov's finite-regularity ($C^{r_k}$) questions on p. 67 remain open.
- **Lower-bound scope**: Theorems 2 and 3 exclude linear differential right inverses with smooth coefficients for $q \le Q(n, m)$. They do not establish non-openness of the nonlinear operators $\Psi_m$ or $\Omega_m$ at equality $q = Q(n, m)$ (recall that for single-point finite jets, $q = Q(n, m)$ suffices by [gromov-74-higher-metric-dimension](../gromov-74-higher-metric-dimension/PROOF.md)).

## Lean verification

- **Toolchain**: `leanprover/lean4:nightly-2026-12-13` (repo `lean-toolchain`).
- **Build check**:
  ```bash
  lake build HigherMetrics
  ```
  Completes cleanly with zero errors, zero warnings, and zero `sorry` across all modules (`8179` jobs).
- **Axiom check** ([`HigherMetrics/Audit.lean`](lean/HigherMetrics/Audit.lean)):
  ```text
  'HigherMetrics.psiM_exact_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HigherMetrics.psiM_no_right_inverse_le_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HigherMetrics.omegaM_no_right_inverse_le_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HigherMetrics.psiM_all_points_openness' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HigherMetrics.omegaM_all_points_openness' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HigherMetrics.higher_periodic_openness' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent paranoid kernel check**:
  ```bash
  lake env leanexport HigherMetrics.Audit -- \
    HigherMetrics.psiM_exact_quadratic \
    HigherMetrics.psiM_no_right_inverse_le_threshold \
    HigherMetrics.omegaM_no_right_inverse_le_threshold \
    HigherMetrics.psiM_all_points_openness \
    HigherMetrics.omegaM_all_points_openness \
    HigherMetrics.higher_periodic_openness > /tmp/higher_metrics.export
  lake env leanchecker-paranoid --from-export /tmp/higher_metrics.export
  ```
  Output (501 MB transitive proof export covering all six theorems):
  ```text
  Lean default kernel accepts the solution
  ```

## Lean files

| File | Content |
|---|---|
| [HigherMetrics.lean](lean/HigherMetrics.lean) | Root library module importing all proof modules |
| [Statement.lean](lean/HigherMetrics/Statement.lean) | Threshold $Q(n, m)$, $\Psi_m$, $\Omega_m$, $k$-freeness, periodic openness, and the 6 locked target propositions |
| [PolynomialElimination.lean](lean/HigherMetrics/PolynomialElimination.lean) | Nonsingularity of the $k \times k$ binomial elimination matrix and exact triangular coefficients for all $1 \le k \le m$ |
| [Quadratic.lean](lean/HigherMetrics/Quadratic.lean) | Exact quadratic decomposition [`psiM_exact_quadratic`](lean/HigherMetrics/Quadratic.lean#L134) |
| [LowerBound.lean](lean/HigherMetrics/LowerBound.lean) | Chart linearization and Spencer lower bound [`psiM_no_right_inverse_le_threshold`](lean/HigherMetrics/LowerBound.lean#L193) |
| [Adjoint.lean](lean/HigherMetrics/Adjoint.lean) | Formal adjoint, multiplier ideal, grouped Leibniz form, and $m$ divergence identities |
| [Seed.lean](lean/HigherMetrics/Seed.lean) | Triangular reverse-map surjectivity and universal seed for $q > Q(n, m)$ |
| [AxisExclusion.lean](lean/HigherMetrics/AxisExclusion.lean) | General $k$-th symbol descent, zero-jet movement, and coordinate-axis avoidance for $|B| \le n$ |
| [AllPoints.lean](lean/HigherMetrics/AllPoints.lean) | Simultaneous $m$-freeness product-ideal cover and [`psiM_all_points_openness`](lean/HigherMetrics/AllPoints.lean#L301) |
| [GramReconstruction.lean](lean/HigherMetrics/GramReconstruction.lean) | Constructive mixed-Gram reconstruction and rational orthogonal-projection formulas for $\Omega_m$ |
| [QuotientTransfer.lean](lean/HigherMetrics/QuotientTransfer.lean) | Triangular transfer proving [`omegaM_no_right_inverse_le_threshold`](lean/HigherMetrics/QuotientTransfer.lean#L201) and [`omegaM_all_points_openness`](lean/HigherMetrics/QuotientTransfer.lean#L899) |
| [Periodic.lean](lean/HigherMetrics/Periodic.lean) | Torus translation/cutoff transfer proving [`higher_periodic_openness`](lean/HigherMetrics/Periodic.lean#L293) |
| [Audit.lean](lean/HigherMetrics/Audit.lean) | Direct typechecks and `#print axioms` checks for all 6 locked theorems |

Shared dependencies reused from this repository: `Gromov` ([de-leo-smooth-openness](../de-leo-smooth-openness/PROOF.md), [gromov-77-microflexibility](../gromov-77-microflexibility/PROOF.md), [gromov-42-curved-targets](../gromov-42-curved-targets/PROOF.md)), `HigherOrderPDE` ([gromov-higher-order-pde](../gromov-higher-order-pde/PROOF.md)), and `PeriodicMetrics` ([gromov-73-periodic-higher-metrics](../gromov-73-periodic-higher-metrics/PROOF.md)).
