# Higher-order isometric immersions and intrinsic quotient fundamental forms (Gromov questions 73–74)

[Gromov, questions 73–74, pp. 66–67](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) (*Geometric, Algebraic, and Analytic Descendants of Nash Isometric Embedding Theorems*, Bull. Amer. Math. Soc. (N.S.) **54** (2017), no. 2, 173–245) asks for the target dimension and flexibility of maps inducing prescribed higher-order metric data and intrinsic graded-quotient fundamental forms. Here we establish, for **every** order $m \ge 1$ and **every** source dimension $n \ge 1$, the sharp differential-inversion threshold, all-points compactly supported openness on $\mathbb{R}^n$, and periodic openness on the flat torus $T^n = \mathbb{R}^n / \mathbb{Z}^n$ for both the fixed-coordinate operator $\Psi_m$ and the intrinsic orthogonal-quotient fundamental form operator $\Omega_m$.

**Partial result.** The results concern smooth maps on Euclidean space and periodic maps on the flat torus.

## Operators and sharp threshold

For integers $n \ge 1$ and $m \ge 1$, write $s_{n,d} = \binom{n+d-1}{d}$ for the dimension of symmetric $d$-tensors on $\mathbb{R}^n$, and define the $m$-th order threshold
```math
Q(n, m) = \sum_{j=1}^m s_{n, 2j} = \sum_{j=1}^m \binom{n + 2j - 1}{2j}.
```
Let $\mathrm{TargetM}(n, m) = \bigoplus_{j=1}^m \mathrm{Sym}^{2j}(\mathbb{R}^n)^*$ denote the space of $m$-tuples of symmetric $2j$-tensors on $\mathbb{R}^n$, of total real dimension $Q(n, m)$.

For a smooth map $f \colon \mathbb{R}^n \to \mathbb{R}^q$:

1. **Fixed-coordinate $`m`$-th order metric operator** $`\Psi_m`$: for each $`j \in \{1, \dots, m\}`$ and symmetric $2j$-index $`t \in \mathrm{Sym}^{2j}(\{1, \dots, n\})`$,
   ```math
   \Psi_m(f)(x)_{(j, t)} = \frac{1}{(2j)!} \sum_{\sigma \in S_{2j}} \left\langle \partial_{t_{\sigma(1)} \cdots t_{\sigma(j)}} f(x),\; \partial_{t_{\sigma(j+1)} \cdots t_{\sigma(2j)}} f(x) \right\rangle.
   ```
   Its linearization $D\Psi_m(f)[u]$ (`linPsiM`) is the corresponding bilinear symmetrized sum.
2. **Osculating freeness and intrinsic orthogonal-quotient operator** $`\Omega_m`$: for $k \ge 0$, let $`\mathrm{Osc}_k f(x) = \mathrm{span}\{\partial^\alpha f(x) : 1 \le |\alpha| \le k\} \subseteq \mathbb{R}^q`$, and let $P_k(x) \colon \mathbb{R}^q \to \mathrm{Osc}_k f(x)$ be the orthogonal projection (with $P_0 = 0$). A map $f$ is **$`k`$-free** at $x$ (`OsculatingFree k f x`) if the partial derivative vectors $`\{\partial^\alpha f(x) : 1 \le |\alpha| \le k\}`$ are linearly independent over $\mathbb{R}$. Set
   ```math
   \Omega_m(f)(x)_{(j, t)} = \frac{1}{(2j)!} \sum_{\sigma \in S_{2j}} \left\langle (I - P_{j-1}(x))\partial_{t_{\sigma(1)} \cdots t_{\sigma(j)}} f(x),\; (I - P_{j-1}(x))\partial_{t_{\sigma(j+1)} \cdots t_{\sigma(2j)}} f(x) \right\rangle.
   ```
   This is Gromov's graded-quotient pushforward metric $G^\circ = \mathrm{sym}^\oplus (D^{[m]} f)^*(H)$ (p. 67): $j = 1$ gives the induced metric $g$, $j = 2$ gives $`\mathrm{Sym}\,\langle \mathrm{II}, \mathrm{II}\rangle`$ from the normal second fundamental form, $j = 3$ gives the symmetrized squared normal third fundamental form, and so on through order $m$.

An operator $\Phi \colon C^\infty(\mathbb{R}^n, \mathbb{R}^q) \to C^\infty(\mathbb{R}^n, \mathrm{TargetM}(n, m))$ is **uniformly compactly open** at $Y$ for compact $K \subset \mathop{\mathrm{int}} L$ (`UniformCompactOpen`) if for every $k \in \mathbb{N}$ and $r > 0$ there exist $s \in \mathbb{N}$ and $\varepsilon > 0$ such that for every map $X$ smooth on a neighborhood of $L$ with $`\|X - Y\|_{C^s(L)} \le \varepsilon`$ and every smooth $e \colon \mathbb{R}^n \to \mathrm{TargetM}(n, m)$ vanishing outside $K$ with $`\|e\|_{C^s} \le \varepsilon`$, there exists a smooth $u \colon \mathbb{R}^n \to \mathbb{R}^q$ vanishing outside $L$ with $`\|u\|_{C^k} \le r`$ and $\Phi(X + u) = \Phi(X) + e$. A set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ is **strong-generic** (`StrongGeneric`) if it is open and dense in the strong Whitney $C^\infty$ topology. A map is **periodic** (`PeriodicMap`) if it is smooth and $\mathbb{Z}^n$-periodic (a smooth map on $T^n = \mathbb{R}^n / \mathbb{Z}^n$).

## Lean statements

1. **Exact quadraticity of** $`\Psi_m`$ — [`HigherMetrics.psiM_exact_quadratic`](lean/HigherMetrics/Quadratic.lean#L134) (`TargetPsiMQuadratic`).
   For all $n, q, m \in \mathbb{N}$ and all smooth $f, u \colon \mathbb{R}^n \to \mathbb{R}^q$,
   ```math
   \Psi_m(f + u) = \Psi_m(f) + D\Psi_m(f)[u] + \Psi_m(u).
   ```

2. **Sharp lower bound for** $`D\Psi_m`$ — [`HigherMetrics.psiM_no_right_inverse_le_threshold`](lean/HigherMetrics/LowerBound.lean#L193) (`TargetPsiMLowerBound`).
   For all $n \ge 1$, $m \ge 1$, $q \le Q(n, m)$, every nonempty open chart $O \subseteq \mathbb{R}^n$ with basepoint $p \in O$, and every smooth map $X \colon O \to \mathbb{R}^q$, the linearization $D\Psi_m(X)$ has no linear differential right inverse $R$ with smooth coefficients on $O$.

3. **Sharp lower bound for** $`D\Omega_m`$ — [`HigherMetrics.omegaM_no_right_inverse_le_threshold`](lean/HigherMetrics/QuotientTransfer.lean#L201) (`TargetOmegaMLowerBound`).
   For all $n \ge 1$, $m \ge 1$, $q \le Q(n, m)$, every nonempty open chart $O \subseteq \mathbb{R}^n$ with basepoint $p \in O$, and every smooth map $X \colon O \to \mathbb{R}^q$ that is $(m - 1)$-free at every point of $O$, the Gateaux linearization $D\Omega_m(X)$ has no linear differential right inverse $R$ with smooth coefficients on $O$. In particular, for $m = 2$ this resolves the $\Omega_2$ right-inverse lower bound noted as open in [gromov-higher-order-pde](../gromov-higher-order-pde/PROOF.md).

4. **All-points openness and universal differential right inverse for** $`\Psi_m`$ — [`HigherMetrics.psiM_all_points_openness`](lean/HigherMetrics/AllPoints.lean#L301) (`TargetPsiMAllPointsOpen`).
   For all $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$, there exist a finite jet order $d$, a single smooth differential right inverse $M$ (`DiffRule`) on an open jet domain $M.\mathrm{domain}$, and a strong-generic set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ such that every $X \in \mathcal{U}$ is $m$-free at every point of $\mathbb{R}^n$, satisfies $j^d X(x) \in M.\mathrm{domain}$ for all $x \in \mathbb{R}^n$, obeys $D\Psi_m(X)[M(j^d X, j^d h)] = h$ for every smooth $h \colon \mathbb{R}^n \to \mathrm{TargetM}(n, m)$, and has $\Psi_m$ uniformly compactly open at $X$ for all compact $K \subset \mathop{\mathrm{int}} L \subset \mathbb{R}^n$.

5. **All-points openness for intrinsic quotient forms** $`\Omega_m`$ — [`HigherMetrics.omegaM_all_points_openness`](lean/HigherMetrics/QuotientTransfer.lean#L899) (`TargetOmegaMAllPointsOpen`).
   For all $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$, there exists a strong-generic set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ of everywhere $m$-free maps such that $\Omega_m$ is uniformly compactly open at every $X \in \mathcal{U}$ for all compact $K \subset \mathop{\mathrm{int}} L \subset \mathbb{R}^n$.

6. **Periodic openness for $`\Psi_m`$ and $`\Omega_m`$ on the flat torus** $`T^n`$ — [`HigherMetrics.higher_periodic_openness`](lean/HigherMetrics/Periodic.lean#L293) (`TargetPeriodicOpen`).
   For all $n \ge 1$, $m \ge 1$, and $q > Q(n, m)$, there exists a set $`\mathcal{U}_{\mathrm{per}}`$ of periodic maps $\mathbb{R}^n \to \mathbb{R}^q$, open and dense among periodic maps in the $C^\infty$ topology, such that every $`Y \in \mathcal{U}_{\mathrm{per}}`$ is everywhere $m$-free and both $\Psi_m$ and $\Omega_m$ are locally open on periodic maps and periodic target fields near $Y$: for every $k \in \mathbb{N}$ and $r > 0$ there exist $s \in \mathbb{N}$ and $\varepsilon > 0$ such that whenever $X$ and $e$ are periodic with $`\|X - Y\|_{C^s} \le \varepsilon`$ and $`\|e\|_{C^s} \le \varepsilon`$, there exists a periodic $u$ with $`\|u\|_{C^k} \le r`$ solving $\Psi_m(X + u) = \Psi_m(X) + e$ (and similarly for $\Omega_m$).

## Scope and what is not proved

- **Local vs. global**: Theorems 4–6 prove local openness near generic smooth maps. Global realization of arbitrary large metric tuples $(g, H_2, \dots, H_m)$ is not proved.
- **Source and target geometry**: Theorems 1–6 are stated for $\mathbb{R}^n$ and the flat torus $T^n = \mathbb{R}^n/\mathbb{Z}^n$ into Euclidean space $\mathbb{R}^q$. General curved source manifolds and non-Euclidean targets are not addressed here.
- **Regularity**: All theorems are in the $C^\infty$ category; Gromov's finite-regularity ($C^{r_k}$) questions on p. 67 remain open.
- **Lower-bound scope**: Theorems 2 and 3 exclude linear differential right inverses with smooth coefficients for $q \le Q(n, m)$. They do not establish non-openness of the nonlinear operators $\Psi_m$ or $\Omega_m$ at equality $q = Q(n, m)$ (recall that for single-point finite jets, $q = Q(n, m)$ suffices by [gromov-74-higher-metric-dimension](../gromov-74-higher-metric-dimension/PROOF.md)).

[Detailed proof sketch](docs/higher_openness.md)

## Verification

Run `lake build HigherMetrics`. The [audit](lean/HigherMetrics/Audit.lean) checks the six declarations against their [statements](lean/HigherMetrics/Statement.lean) and prints their axiom dependencies.
