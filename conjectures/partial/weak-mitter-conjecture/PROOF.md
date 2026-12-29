# Weak Mitter Conjecture (Finite-Dimensional Euclidean Estimation Algebras)

## Status

**Category (Rule 6.2):** Partial Lean 4 formalization together with a complete unformalized mathematical proof candidate.

- **Locked target statement (Lean 4, verified):** [`WeakMitter.WeakMitterConjectureStatement`](lean/WeakMitter/Statement.lean) matches [AIM Problem 885](https://github.com/MColbrook/AIM/blob/main/problems/885-must-observations-be-affine-in-every-finite-dimensional-euclidean-estimation-algebra.md) quantifier-for-quantifier (see [docs/source_audit.md](docs/source_audit.md)).
- **Lean-verified foundation (Steps 1–2, zero `sorry`, zero warnings, standard axioms only):**
  - [`WeakMitter.Statement`](lean/WeakMitter/Statement.lean): $C^\infty(\mathbb{R}^n; \mathbb{R})$ (`SmoothFn`), `zakaiOp`, `mulOp`, `estimationAlgebra`, `IsAffine`, `WeakMitterConjectureStatement`.
  - [`WeakMitter.DifferentialAlgebra`](lean/WeakMitter/DifferentialAlgebra.lean): faithful differential operator representation (`evalDiffOp_injective`), order filtration, principal symbol, Poisson bracket (`symbol_bracketDiffOp`), Zakai principal symbol (`symbol_zakaiDiffOp_two`), and inclusion `estimationAlgebra_le_diffOpSubalgebra`.
  - [`WeakMitter.Polynomiality`](lean/WeakMitter/Polynomiality.lean): finite-dimensional order bound (`exists_order_bound`), multivariate polynomiality from vanishing iterated directional derivatives (`exists_mvPoly_of_iter_dirDeriv_eq_zero`), **Ocone's theorem** (`ocone_degree_le_two`, `ocone_quadratic`), and **Killing vector polynomiality** (`killing_vector_poly`).
- **Remaining unformalized steps (Steps 3–6 below):** `QuadraticReduction.lean`, `PoissonObstruction.lean`, `EvenSphereZero.lean`, and `CommutatorContradiction.lean`. The full Weak Mitter Conjecture is **not yet Lean-verified**.

---

## Problem Statement

Let $n, m \ge 1$ (the Lean statement quantifies over all $n, m : \mathbb{N}$), and let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $h = (h_1, \dots, h_m) : \mathbb{R}^n \to \mathbb{R}^m$ be real $C^\infty$ functions. On the real vector space $C^\infty(\mathbb{R}^n; \mathbb{R})$ define the Stratonovich Zakai operator and observation multiplication operators
$$L_0 \varphi = \frac{1}{2}\Delta \varphi - \sum_{i=1}^n f_i \partial_i \varphi - (\mathrm{div}\,f)\varphi - \frac{1}{2}\sum_{j=1}^m h_j^2 \varphi, \qquad M_{h_j}\varphi = h_j \varphi.$$
Let $E$ be the smallest real Lie subalgebra of differential operators on $C^\infty(\mathbb{R}^n; \mathbb{R})$ containing $L_0, M_{h_1}, \dots, M_{h_m}$ under $[A, B] = AB - BA$.

**Theorem (Weak Mitter Conjecture).** *If $\dim_{\mathbb{R}} E < \infty$, then every $h_j$ is affine on $\mathbb{R}^n$: there exist $a_j \in \mathbb{R}^n$ and $b_j \in \mathbb{R}$ such that $h_j(x) = a_j \cdot x + b_j$ for all $x \in \mathbb{R}^n$.*

No rank, observability, gradient-drift, polynomial-coefficient, or constant-Wong-matrix assumption is imposed.

---

## Verified Lean Theorems and Checks

Build and axiom verification for the current library `WeakMitter` (imported by [`lean/All.lean`](../../../lean/All.lean)):

```bash
lake build WeakMitter
```

Axiom check on the main verified theorems (`[propext, Classical.choice, Quot.sound]` only):

| Theorem | Module | Role |
|---|---|---|
| [`WeakMitter.WeakMitterConjectureStatement`](lean/WeakMitter/Statement.lean) | `WeakMitter.Statement` | Locked conjecture target |
| [`WeakMitter.evalDiffOp_injective`](lean/WeakMitter/DifferentialAlgebra.lean) | `WeakMitter.DifferentialAlgebra` | Uniqueness of differential operator representation |
| [`WeakMitter.symbol_bracketDiffOp`](lean/WeakMitter/DifferentialAlgebra.lean) | `WeakMitter.DifferentialAlgebra` | Principal symbol of commutator equals Poisson bracket |
| [`WeakMitter.estimationAlgebra_le_diffOpSubalgebra`](lean/WeakMitter/DifferentialAlgebra.lean) | `WeakMitter.DifferentialAlgebra` | Every element of $E$ is a differential operator |
| [`WeakMitter.exists_order_bound`](lean/WeakMitter/Polynomiality.lean) | `WeakMitter.Polynomiality` | $\dim_{\mathbb{R}} E < \infty \implies \exists K,\, \forall P \in E,\, \mathrm{ord}(P) \le K$ |
| [`WeakMitter.exists_mvPoly_of_iter_dirDeriv_eq_zero`](lean/WeakMitter/Polynomiality.lean) | `WeakMitter.Polynomiality` | Smooth $g$ with $D_v^M g \equiv 0$ is a polynomial of degree $\le M - 1$ |
| [`WeakMitter.ocone_degree_le_two`](lean/WeakMitter/Polynomiality.lean) | `WeakMitter.Polynomiality` | Every multiplication operator in $E$ is a polynomial of degree $\le 2$ |
| [`WeakMitter.ocone_quadratic`](lean/WeakMitter/Polynomiality.lean) | `WeakMitter.Polynomiality` | Explicit symmetric quadratic representation of every $g \in U_0$ |
| [`WeakMitter.killing_vector_poly`](lean/WeakMitter/Polynomiality.lean) | `WeakMitter.Polynomiality` | Smooth vector field with $D_\xi^M(c(x)\cdot\xi) \equiv 0$ has polynomial components of degree $\le M$ |

---

## Complete Mathematical Proof Candidate

Write $D_i = \partial_i - f_i$ ($1 \le i \le n$), Wong's curvature tensor $\omega_{ij} = \partial_j f_i - \partial_i f_j = [D_i, D_j]$, and
$$\eta = \frac{1}{2}\mathrm{div}\,f + \frac{1}{2}|f|^2 + \frac{1}{2}\sum_{j=1}^m h_j^2,$$
so that
$$L_0 = \frac{1}{2}\sum_{i=1}^n D_i^2 - \eta.$$
Let $U_0 = \{ g \in C^\infty(\mathbb{R}^n) : M_g \in E \}$.

### Step 1: Differential Algebra, Order Bound, Ocone's Theorem, and Killing Vector Polynomiality *(Lean-verified)*

Every $T \in E$ has a unique representation $T = \sum_\alpha c_\alpha \partial^\alpha$ with smooth coefficients $c_\alpha \in C^\infty(\mathbb{R}^n)$ (`evalDiffOp_injective`). Since $\dim_{\mathbb{R}} E < \infty$, there exists $K \in \mathbb{N}$ such that $\mathrm{ord}(P) \le K$ for all $P \in E$ (`exists_order_bound`).

The principal symbol of $L_0$ of order $2$ is $\sigma_2(L_0)(x, \xi) = \frac{1}{2}|\xi|^2$, and the principal symbol of a commutator satisfies $\sigma_{d_1+d_2-1}([P, Q]) = \{\sigma_{d_1}(P), \sigma_{d_2}(Q)\}$ (`symbol_bracketDiffOp`), where
$$\{F, G\}(x, \xi) = \sum_{i=1}^n \left(\partial_{\xi_i} F \, \partial_{x_i} G - \partial_{x_i} F \, \partial_{\xi_i} G\right).$$
Iterating $\mathrm{ad}_{L_0}$ $M$ times on any $P \in E$ of order $\le d$ with $d + M > K$ yields
$$(\xi \cdot \nabla_x)^M \big(\sigma_d(P)(x, \xi)\big) = 0 \qquad \forall x, \xi \in \mathbb{R}^n$$
(`iter_adZakai_symbol_zero`).

- **Scalar polynomiality ($d = 0$):** Along each line $t \mapsto g(t x)$, vanishing of the $M$-th derivative forces $g$ to coincide with its degree-$(M-1)$ Taylor polynomial at $0$ (`exists_mvPoly_of_iter_dirDeriv_eq_zero`).
- **Ocone's theorem:** Direct calculation gives $[[L_0, M_a], M_b] = M_{\nabla a \cdot \nabla b}$ (`double_bracket_zakai_mulOp`). If $g \in U_0$ has polynomial degree $D \ge 3$, evaluating along a ray where the top homogeneous part $g_D(x_0) \neq 0$ and applying Cauchy–Schwarz to $(x_0 \cdot \nabla g(t x_0))^2 \le |x_0|^2 |\nabla g(t x_0)|^2$ shows $\deg(|\nabla g|^2) \ge 2D - 2 > D$; iterating contradicts $\deg \le K$. Hence every $g \in U_0$ has degree $\le 2$ (`ocone_degree_le_two`, `ocone_quadratic`).
- **Killing vector polynomiality ($d = 1$):** If $c_1, \dots, c_n \in C^\infty(\mathbb{R}^n)$ satisfy $(\xi \cdot \nabla_x)^M(\sum_k c_k(x)\xi_k) = 0$ for all $x, \xi$, then setting $\xi = e_k + b v$ and extracting the $b^{M+1}$ and $b^M$ coefficients yields (for $B = v \cdot c$ and $A = c_k$):
  $$D_v^M B = 0, \qquad D_v^M A + M D_{e_k}(D_v^{M-1} B) = 0.$$
  Applying $D_v$ and commuting $D_v$ with $D_{e_k}$ gives $D_v^{M+1} c_k = 0$ for all $v$, so each $c_k$ is a polynomial of total degree $\le M$ (`killing_vector_poly`).

### Step 2: Reduction to a Standard Quadratic Element *(remaining: `QuadraticReduction.lean`)*

Assume for contradiction that some $h_{j_0}$ is not affine. By Ocone's theorem (`ocone_quadratic`),
$$h_{j_0}(x) = \frac{1}{2} x^\top A x + b^\top x + c_0$$
with a real symmetric matrix $A \neq 0$.

**Orthogonal and translation invariance:** For any orthogonal matrix $Q \in O(n)$ and vector $v \in \mathbb{R}^n$, setting $T(x) = Q x + v$, $\tilde{f}(y) = Q f(T^{-1} y)$, and $\tilde{h}_j(y) = h_j(T^{-1} y)$, pullback $\Phi(\varphi) = \varphi \circ T$ is a linear automorphism of $C^\infty(\mathbb{R}^n; \mathbb{R})$ satisfying $\Phi^{-1} L_0 \Phi = \tilde{L}_0$ and $\Phi^{-1} M_{h_j} \Phi = M_{\tilde{h}_j}$. Hence $\tilde{E} \cong E$ as Lie algebras, preserving $\dim_{\mathbb{R}} \tilde{E} < \infty$.

Diagonalizing $A$ by an orthogonal change of coordinates (`Matrix.IsHermitian.eigenvectorBasis`), we obtain
$$h_{j_0}(x) = \frac{1}{2}\sum_{i=1}^n \mu_i x_i^2 + \sum_{i=1}^n b_i x_i + c_0, \qquad \lambda := \max_{1 \le i \le n} |\mu_i| > 0.$$
Define the bilinear operation on $U_0$:
$$a \star b := \frac{1}{2} \nabla a \cdot \nabla b = \frac{1}{2}[[L_0, M_a], M_b] \in U_0.$$
1. Set $u_1 = h_{j_0} \star h_{j_0} = \frac{1}{2}\sum_i (\mu_i x_i + b_i)^2 \in U_0$, and recursively $u_{k+1} = u_1 \star u_k \in U_0$. The quadratic part of $u_k$ is $\frac{1}{2}\sum_i \mu_i^{2k} x_i^2$ (note $u_k$ has diagonal Hessian $\mathrm{diag}(\mu_i^{2k})$). By Vandermonde interpolation on the distinct nonzero values of $\{\mu_i^2\}$, a real linear combination $q_0 \in U_0$ has quadratic part $\frac{1}{2}\sum_{|\mu_i|=\lambda} x_i^2$ and no quadratic terms for $|\mu_i| < \lambda$.
2. Replacing $q_0$ by $q_1 := q_0 \star q_0 \in U_0$, then translating the coordinates $\{i : |\mu_i| = \lambda\}$ to eliminate the linear terms of $q_1$ (leaving $q_1(x) = \frac{1}{2}\sum_{|\mu_i|=\lambda} x_i^2 + \text{const}$), and taking $q_A := q_1 \star q_1 \in U_0$, we obtain
   $$q_A(x) = \frac{1}{2}\sum_{|\mu_i|=\lambda} x_i^2 \in U_0.$$
3. Negating $h_{j_0}$ (which leaves $L_0$ and $E$ unchanged!) if necessary so that $+\lambda$ occurs among the $\mu_i$, and permuting coordinates (an orthogonal transformation) so that $\{i : \mu_i = +\lambda\} = \{1, \dots, r\}$ with $1 \le r \le n$, form
   $$v := \frac{1}{2}\Big(q_A + \frac{1}{\lambda}(q_A \star h_{j_0})\Big) \in U_0.$$
   For $i \le r$ ($\mu_i = +\lambda$), the $x_i^2$ coefficient is $\frac{1}{2}(\frac{1}{2} + \frac{1}{2}) = \frac{1}{2}$; for $i > r$ with $\mu_i = -\lambda$, it cancels to $\frac{1}{2}(\frac{1}{2} - \frac{1}{2}) = 0$; for $|\mu_i| < \lambda$, it is $0$.
4. Repeating the squaring-translation-squaring step ($v \mapsto v \star v$, translate $x_1, \dots, x_r$ to kill linear terms, square again) produces:
   - $q(x) = \frac{1}{2}\sum_{i=1}^r x_i^2 \in U_0$ (exact, zero linear and constant terms!), and
   - $h_{j_0}(x', x'') = \frac{\lambda}{2}|x'|^2 + \frac{1}{2}\sum_{i=r+1}^n \mu_i x_i^2 + \sum_{i=1}^n \tilde{b}_i x_i + \tilde{c}_0$ with $\lambda > 0$ and zero $x'\cdot x''$ cross-terms.

Write $x = (x', x'') \in \mathbb{R}^r \times \mathbb{R}^{n-r}$, $\xi = (\xi', \xi'') \in \mathbb{R}^r \times \mathbb{R}^{n-r}$, and $R = \sum_{i=1}^r x_i \partial_i$.

### Step 3: Commutators $X, Y, Z$ and the $\mathfrak{sl}_2$ Symbol Triple *(algebra verified symbolically)*

Since $q \in U_0$ and $L_0 \in E$, the operators
$$X := [L_0, M_q], \qquad Y := [L_0, X], \qquad Z := [Y, X] - 2Y$$
all belong to $E$. Setting $a_k := \sum_{i=1}^r x_i \omega_{ki} = \sum_{i=1}^r x_i (\partial_i f_k - \partial_k f_i)$ ($1 \le k \le n$) and $y_0 := R\eta + \frac{1}{2}\sum_{k=1}^n \partial_k a_k$, exact expansion gives:
$$\begin{aligned}
X &= \sum_{i=1}^r x_i D_i + \frac{r}{2}, \\
Y &= \sum_{i=1}^r D_i^2 + \sum_{k=1}^n a_k D_k + y_0, \\
Z &= \sum_{k=1}^r (a_k - R a_k) D_k - \sum_{k=r+1}^n (R a_k + 2 a_k) D_k + z_0,
\end{aligned}$$
where
$$z_0 = \sum_{k=1}^n a_k^2 + \sum_{i=1}^r \partial_i a_i - (R + 2) y_0.$$

In particular, $E$ contains operators of orders $0, 1, 2, 1$ with principal symbols:
$$E_+ := \sigma_0(M_q) = \frac{1}{2}|x'|^2, \qquad H_0 := \sigma_1(X) = x'\cdot\xi', \qquad E_- := \sigma_2\!\left(\frac{1}{2}Y\right) = \frac{1}{2}|\xi'|^2,$$
and
$$Z_0 := \sigma_1(Z) = \sum_{k=1}^r (1 - R) a_k\,\xi_k - \sum_{k=r+1}^n (R + 2) a_k\,\xi_k.$$
Notice that $(E_+, H_0, E_-)$ form an $\mathfrak{sl}_2$-triple under the Poisson bracket:
$$\{H_0, E_+\} = 2 E_+, \qquad \{H_0, E_-\} = -2 E_-, \qquad \{E_-, E_+\} = H_0.$$
Furthermore:
1. By **Killing vector polynomiality** (`killing_vector_poly`, Step 1) applied to $Z \in E$ (order $\le 1$), every coefficient of $Z_0$ — namely $(1 - R) a_k$ for $k \le r$ and $(R + 2) a_k$ for $k > r$ — is a **polynomial in $(x', x'')$** of total degree $\le K$!
2. Notice the identity $\sum_{k=1}^r x_k a_k = \sum_{k,i=1}^r x_k x_i \omega_{ki} = 0$ by skew-symmetry $\omega_{ki} = -\omega_{ik}$. Applying $1 - R$ to $\sum_{k=1}^r x_k a_k = 0$ gives $\sum_{k=1}^r x_k (1 - R) a_k = 0$. Therefore
   $$\{E_+, Z_0\} = -\sum_{k=1}^r x_k \partial_{\xi_k} Z_0 = -\sum_{k=1}^r x_k (1 - R) a_k = 0.$$

### Step 4: Universal Positive-Weight $\mathfrak{sl}_2$-Poisson Obstruction *(remaining: `PoissonObstruction.lean`)*

Define $\mathcal{S}_d(E) := \{ F : \exists P \in E,\ \mathrm{ord}(P) \le d \text{ and } \sigma_d(P) = F \}$. By `symbol_bracketDiffOp`, $\mathcal{S}_d(E)$ is a real vector space, $\mathcal{S}_d(E) = \{0\}$ for all $d > K$, and $\{F, G\} \in \mathcal{S}_{d_1 + d_2 - 1}(E)$ whenever $F \in \mathcal{S}_{d_1}(E)$, $G \in \mathcal{S}_{d_2}(E)$, and $d_1 + d_2 \ge 1$.

For any polynomial $F(x', \xi', x'', \xi'')$ on $\mathbb{R}^n \times \mathbb{R}^n$, notice that
$$\{H_0, F\} = (x'\cdot\nabla_{x'} - \xi'\cdot\nabla_{\xi'}) F.$$
Thus a monomial of $x'$-degree $A$ and $\xi'$-degree $B$ is an eigenvector of $\mathrm{ad}_{H_0}$ with eigenvalue (weight) $w = A - B \in \mathbb{Z}$. Since $H_0 \in \mathcal{S}_1(E)$, $\mathrm{ad}_{H_0}$ preserves $\mathcal{S}_d(E)$ for every $d \ge 1$, so by Lagrange interpolation in $\mathrm{ad}_{H_0}$, every $H_0$-weight component $F_w$ of a polynomial $F \in \mathcal{S}_d(E)$ also belongs to $\mathcal{S}_d(E)$.

**Lemma 4.1 (Bihomogeneous Positive-Weight Poisson Growth).** *Let $r \ge 1$ and let $F(x', \xi')$ be a nonzero polynomial on $\mathbb{R}^r \times \mathbb{R}^r$ that is homogeneous of degree $A$ in $x'$ and degree $B$ in $\xi'$, with weight $w := A - B > 0$, satisfying $x' \cdot \nabla_{\xi'} F \equiv 0$. Then the $(x', \xi')$-Poisson double bracket $\{\{E_-, F\}, F\}_{x',\xi'}$ is not identically zero.*

*Proof.* Since $F \not\equiv 0$ and is bihomogeneous, $F^2$ attains a strictly positive maximum $M^2 > 0$ ($M := F(x'_0, \xi'_0) \neq 0$) on the compact set $S^{r-1} \times S^{r-1}$ at some point $(x'_0, \xi'_0)$.
- **Case $B = 0$:** Then $F = F(x')$ is independent of $\xi'$ and $A = w \ge 1$. Direct computation gives $\{\{E_-, F\}, F\}_{x',\xi'} = |\nabla_{x'} F|^2$. By Euler's identity $x'_0 \cdot \nabla_{x'} F(x'_0) = A M$, Cauchy–Schwarz yields $|\nabla_{x'} F(x'_0)|^2 \ge A^2 M^2 = w^2 M^2 > 0$.
- **Case $B \ge 1$:** By Lagrange multipliers on $S^{r-1} \times S^{r-1}$ combined with Euler's identities $x'_0 \cdot \nabla_{x'} F = A M$ and $\xi'_0 \cdot \nabla_{\xi'} F = B M$, at $(x'_0, \xi'_0)$ we have
  $$\nabla_{x'} F = A M x'_0, \qquad \nabla_{\xi'} F = B M \xi'_0.$$
  Since $x'_0 \cdot \nabla_{\xi'} F(x'_0, \xi'_0) = 0$ and $B M \neq 0$, we get $x'_0 \perp \xi'_0$.
  Consider the rotation curve $\tilde{x}(\theta) = \cos\theta\, x'_0 + \sin\theta\, \xi'_0$, $\tilde{\xi}(\theta) = -\sin\theta\, x'_0 + \cos\theta\, \xi'_0$, which lies in $S^{r-1} \times S^{r-1}$ for all $\theta \in \mathbb{R}$. Put $\psi(\theta) := F(\tilde{x}(\theta), \tilde{\xi}(\theta))$. Since $\psi(\theta)^2 \le M^2 = \psi(0)^2$, the second derivative test gives $M \psi''(0) \le 0$.
  On the other hand, for every fixed $\theta$, the hypothesis $\tilde{x}(\theta) \cdot \nabla_{\xi'} F(\tilde{x}(\theta), \eta) \equiv 0$ implies that $u \mapsto F(\tilde{x}(\theta), \tilde{\xi}(\theta) + u\,\tilde{x}(\theta))$ is constant. Taking $u = \tan\theta$ (for $|\theta| < \pi/2$), we have $\tilde{\xi}(\theta) + \tan\theta\,\tilde{x}(\theta) = (\cos\theta)^{-1}\xi'_0$, and by bihomogeneity $(A, B)$:
  $$\psi(\theta) = F\!\left(\cos\theta\,(x'_0 + \tan\theta\,\xi'_0),\, (\cos\theta)^{-1}\xi'_0\right) = (\cos\theta)^{A-B} h(\tan\theta) = (\cos\theta)^w h(\tan\theta),$$
  where $h(s) := F(x'_0 + s\xi'_0, \xi'_0)$. Differentiating twice at $\theta = 0$ (using $h(0) = M$, $h'(0) = \xi'_0 \cdot \nabla_{x'} F = A M (\xi'_0 \cdot x'_0) = 0$) gives
  $$\psi''(0) = h''(0) - w M, \qquad \text{hence } M h''(0) \le w M^2.$$
  Now evaluate $\{\{E_-, F\}, F\}_{x',\xi'}$ at $(x'_0, \xi'_0)$. Since $\{E_-, F\}_{x',\xi'} = \sum_{j=1}^r \xi_j \partial_{x_j} F$,
  $$\{\{E_-, F\}, F\}_{x',\xi'} = \sum_{i=1}^r \left(\partial_{x_i} F + \sum_{j=1}^r \xi_j \partial_{\xi_i}\partial_{x_j} F\right)\partial_{x_i} F - \sum_{i=1}^r \left(\sum_{j=1}^r \xi_j \partial_{x_i}\partial_{x_j} F\right)\partial_{\xi_i} F.$$
  At $(x'_0, \xi'_0)$, substitute $\nabla_{x'} F = A M x'_0$ and $\nabla_{\xi'} F = B M \xi'_0$:
  1. $\sum_i (\partial_{x_i} F)^2 = A^2 M^2$.
  2. Differentiating $\sum_i x_i \partial_{\xi_i} F \equiv 0$ with respect to $x_j$ gives $\sum_i x_i \partial_{x_j}\partial_{\xi_i} F = -\partial_{\xi_j} F$. Contracting with $A M \xi_{0,j}$ yields
     $$A M \sum_{i,j} x_{0,i} \xi_{0,j} \partial_{\xi_i}\partial_{x_j} F = -A M \sum_j \xi_{0,j} \partial_{\xi_j} F = -A B M^2.$$
  3. Finally, $-B M \sum_{i,j} \xi_{0,i} \xi_{0,j} \partial_{x_i}\partial_{x_j} F = -B M h''(0)$.
  Combining these three terms with $M h''(0) \le w M^2 = (A - B) M^2$:
  $$\{\{E_-, F\}, F\}_{x',\xi'}(x'_0, \xi'_0) = A^2 M^2 - A B M^2 - B M h''(0) \ge A(A - B)M^2 - B(A - B)M^2 = (A - B)^2 M^2 = w^2 M^2 > 0.$$
  $\square$

**Proposition 4.2 (No Polynomial Symbol of Weight $w \ge 2$ in $\ker \mathrm{ad}_{E_+}$).** *Let $D \ge 1$ and let $F \in \mathcal{S}_D(E)$ be a polynomial in $(x, \xi)$ of pure $H_0$-weight $w \ge 2$ such that $\{E_+, F\} = 0$. Then $F \equiv 0$.*

*Proof.* Suppose $F \not\equiv 0$. Decompose $F = \sum_{T \ge T_{\min}} F^{(T)}$ by total $(x', \xi')$-degree $T = A + B$, with $F_{\min} := F^{(T_{\min})} \not\equiv 0$. Because $F$ has fixed weight $w = A - B$, $F_{\min}$ has fixed bidegree $(A_{\min}, B_{\min}) = ((T_{\min}+w)/2, (T_{\min}-w)/2)$ in $(x', \xi')$. Fixing $(x''_0, \xi''_0)$ where $F_{\min}(\cdot, \cdot, x''_0, \xi''_0) \not\equiv 0$, the constraint $\{E_+, F\} = -x'\cdot\nabla_{\xi'} F = 0$ is homogeneous in $(x', \xi')$, so $x'\cdot\nabla_{\xi'} F_{\min} \equiv 0$.

Consider $F_{\mathrm{new}} := \{\{E_-, F\}, F\} \in \mathcal{S}_{2D}(E)$ (since $\mathrm{ord}(E_-) = 2$ and $\mathrm{ord}(F) \le D \implies (2 + D - 1) + D - 1 = 2D$).
- By the Jacobi identity, $\{H_0, F_{\mathrm{new}}\} = (2w - 2) F_{\mathrm{new}}$, so $F_{\mathrm{new}}$ has pure weight $2w - 2 \ge w \ge 2$.
- By the Jacobi identity and $\{E_+, F\} = 0$, $\{E_+, \{E_-, F\}\} = -\{H_0, F\} = -w F$, hence
  $$\{E_+, F_{\mathrm{new}}\} = \{\{E_+, \{E_-, F\}\}, F\} + \{\{E_-, F\}, \{E_+, F\}\} = -w\{F, F\} + 0 = 0.$$
- Expand $F_{\mathrm{new}} = \{\{E_-, F\}, F\}_{x',\xi'} + \{\{E_-, F\}, F\}_{x'',\xi''}$ (note $\{E_-, F\} = \{E_-, F\}_{x',\xi'}$ lowers total $(x', \xi')$-degree by $0$). The $(x', \xi')$-bracket lowers total $(x', \xi')$-degree by $2$, so its lowest $(x', \xi')$-degree component has degree $2 T_{\min} - 2$ and equals $\{\{E_-, F_{\min}\}, F_{\min}\}_{x',\xi'}$, which is **nonzero** at $(x''_0, \xi''_0)$ by Lemma 4.1! Meanwhile, the $(x'', \xi'')$-bracket preserves $(x', \xi')$-degree, so every term in it has $(x', \xi')$-degree $\ge 2 T_{\min} > 2 T_{\min} - 2$ and cannot cancel the degree-$(2 T_{\min} - 2)$ term.
Hence $F_{\mathrm{new}} \in \mathcal{S}_{2D}(E)$ is a **nonzero** polynomial of pure weight $2w - 2 \ge 2$ in $\ker \mathrm{ad}_{E_+}$. Iterating $s$ times produces a nonzero element of $\mathcal{S}_{2^s D}(E)$ for every $s \ge 1$, contradicting $\mathcal{S}_d(E) = \{0\}$ for $d > K$. $\square$

**Corollary 4.3 (Structure of $a_k$).** Apply Proposition 4.2 to every weight component of $Z_0 \in \mathcal{S}_1(E) \cap \ker\mathrm{ad}_{E_+}$. Every polynomial coefficient of $Z_0$ has $x'$-degree $\le 2$ (for $k \le r$, weight $A - 1 \le 1 \implies A \le 2$; for $k > r$, weight $A - 0 \le 1 \implies A \le 1$). Therefore:
- For $k > r$: $(R + 2) a_k$ is a polynomial of $x'$-degree $\le 1$ (and vanishes at $x' = 0$ since $a_k(0, x'') = 0$). Since $R + 2$ acts invertibly on smooth functions vanishing at $x' = 0$ (integrating $\frac{d}{dt}(t^2 a_k(t x', x'')) = t ((R+2)a_k)(t x', x'')$), we obtain
  $$a_k(x', x'') = a_k^{(1)}(x', x'') \qquad (k > r),$$
  homogeneous of degree $1$ in $x'$ and polynomial in $(x', x'')$.
- For $k \le r$: $(1 - R) a_k$ is a polynomial of $x'$-degree $\le 2$, and since $a_k(0, x'') = 0$, its $x'$-degree-$0$ and degree-$1$ parts both vanish (since $(1 - R)$ annihilates $x'$-degree $1$!). Wait: $(1 - R)$ annihilates $x'$-degree $1$, so $(1 - R) a_k = -a_k^{(2)}$, where $a_k^{(2)}$ is a **polynomial in $(x', x'')$, homogeneous of degree $2$ in $x'$**. Integrating $\frac{d}{dt}(t^{-1}(a_k(t x', x'') - a_k^{(2)}(t x', x''))) = 0$ gives
  $$a_k(x', x'') = a_k^{(1)}(x', x'') + a_k^{(2)}(x', x'') \qquad (k \le r),$$
  where $a_k^{(1)}(x', x'') = \sum_{i=1}^r x_i \omega_{ki}(0, x'')$ is smooth in $x''$ and homogeneous of degree $1$ in $x'$ (we never need $a_k^{(1)}$ to be polynomial in $x''$!), and $a_k^{(2)}$ is polynomial in $(x', x'')$, homogeneous of degree $2$ in $x'$, and satisfies the tangency identity
  $$\sum_{k=1}^r x_k a_k^{(2)}(x', x'') = 0 \qquad \forall x' \in \mathbb{R}^r,\ x'' \in \mathbb{R}^{n-r}.$$

### Step 5: Even Tangent Vector Field Zero Theorem *(remaining: `EvenSphereZero.lean`)*

**Theorem 5.1.** *Let $r \ge 1$ and let $p : \mathbb{R}^r \to \mathbb{R}^r$ be smooth, homogeneous of degree $2$ ($p(t x) = t^2 p(x)$), and tangent to spheres ($x \cdot p(x) = 0$ for all $x \in \mathbb{R}^r$). Then there exists $e_0 \in S^{r-1}$ ($|e_0| = 1$) such that $p(e_0) = 0$.*

*Proof.*
- If $r = 1$, $x_1 p_1(x_1) = 0 \implies p(1) = 0$.
- Assume $r \ge 2$ and suppose for contradiction that $p(x) \neq 0$ for all $x \in S^{r-1}$ (hence for all $x \neq 0$). Define
  $$v(x) := \frac{|x|}{|p(x)|} p(x) \qquad (x \in \mathbb{R}^r \setminus \{0\}).$$
  Then $v$ is $C^\infty$ on $\mathbb{R}^r \setminus \{0\}$, $|v(x)| = |x|$, $x \cdot v(x) = 0$, and crucially $v$ is **even**: $v(-x) = v(x)$ (since $p(-x) = (-1)^2 p(x) = p(x)$).
- Define the smooth homotopy $g_t(x) := \cos t \cdot x + \sin t \cdot v(x)$ on $\mathbb{R}^r \setminus \{0\}$ for $t \in [0, \pi/2]$. Because $x \perp v(x)$ and $|v(x)| = |x|$, we have $|g_t(x)| = |x|$ for all $t, x$, with $g_0 = \mathrm{id}$ and $g_{\pi/2} = v$.
- Let $S := \{ y \in \mathbb{R}^r : 5/4 < |y|^2 < 7/4 \}$ (an open spherical shell of positive Lebesgue measure). By equal-dimension Sard's theorem (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), the set of critical values of $v$ has Lebesgue measure zero, so there exists a regular value $y_0 \in S$ of $v$.
- Because $|v(x)| = |x|$, the preimage $F := v^{-1}(\{y_0\})$ lies inside the compact sphere $\{|x| = |y_0|\} \subset \mathbb{R}^r \setminus \{0\}$. Since every $x \in F$ is a regular point of $v$, the inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) shows $F$ is discrete, hence **finite**, and gives pairwise disjoint open neighborhoods $U_x \subset \mathbb{R}^r \setminus \{0\}$ ($x \in F$) on which $v|_{U_x}$ is a diffeomorphism with constant Jacobian sign $s_x := \mathrm{sgn}\det Dv(x) \in \{\pm 1\}$. By compactness of the annulus $\{1 \le |x|^2 \le 2\} \setminus \bigcup_{x \in F} U_x$, there exists $\delta > 0$ such that $B_\delta(y_0) \subset S$ and $v^{-1}(B_\delta(y_0)) = \bigsqcup_{x \in F} V_x$ with $V_x := U_x \cap v^{-1}(B_\delta(y_0))$ mapped diffeomorphically onto $B_\delta(y_0)$.
- Pick a smooth nonnegative bump $\varphi \in C_c^\infty(\mathbb{R}^r)$ supported in $B_\delta(y_0) \subset S$ with $\int_{\mathbb{R}^r} \varphi > 0$ (e.g., $\varphi(y) = b(|y - y_0|^2)$ from `ContDiffBump (0 : ℝ)`). Define for $t \in [0, \pi/2]$:
  $$J(t) := \int_{\mathbb{R}^r} \varphi(g_t(x)) \det(Dg_t(x))\,dx,$$
  where the integrand is supported in the compact shell $\overline{S} \subset \mathbb{R}^r \setminus \{0\}$ uniformly in $t$ (since $|g_t(x)| = |x|$).
- **At $t = 0$:** $g_0 = \mathrm{id}$, so $J(0) = \int_{\mathbb{R}^r} \varphi > 0$.
- **At $t = \pi/2$:** $g_{\pi/2} = v$. Splitting the integral over $\bigsqcup_{x \in F} V_x$ and applying the change-of-variables formula (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`) on each $V_x$ gives
  $$J(\pi/2) = \left(\sum_{x \in F} s_x\right) \int_{\mathbb{R}^r} \varphi.$$
  Since $v(-x) = v(x)$ and $0 \notin F$, the map $x \mapsto -x$ is a **fixed-point-free involution** on the finite set $F$, so $|F|$ is **even**! Because every $s_x \in \{\pm 1\} \equiv 1 \pmod 2$, the integer $N := \sum_{x \in F} s_x$ satisfies $N \equiv |F| \equiv 0 \pmod 2$ (simultaneously covering BOTH even and odd $r \ge 2$!).
- **Homotopy invariance ($J'(t) = 0$):** Differentiating under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, uniformly compactly supported in $\overline{S}$) and applying Jacobi's derivative of the determinant $\partial_t(\det A) = \mathrm{tr}(\mathrm{adj}(A)\,\partial_t A)$ together with the Piola identity $\sum_{i=1}^r \partial_i (\mathrm{adj}\,Dg_t)_{ij} = 0$ yields the exact divergence identity
  $$\partial_t\big(\varphi(g_t(x)) \det Dg_t(x)\big) = \sum_{i=1}^r \partial_i\!\left(\varphi(g_t(x)) \sum_{j=1}^r (\mathrm{adj}\,Dg_t(x))_{ij}\,\dot{g}_{t,j}(x)\right).$$
  Integrating over $\mathbb{R}^r$ gives $J'(t) = 0$ by Fubini's theorem (`volume_preserving_piFinSuccAbove`) and the 1D fundamental theorem of calculus (`integral_deriv_eq_sub`), since each vector component vanishes outside $\overline{S}$.
- Hence $J(0) = J(\pi/2) \implies 1 = N \in 2\mathbb{Z}$, a contradiction. $\square$

### Step 6: Exact $W = [Z, X] + Z$ Cancellation and Allegretto–Piepenbrink Contradiction *(remaining: `CommutatorContradiction.lean`)*

Form the operator
$$W := [Z, X] + Z \in E.$$
Using Corollary 4.3, $Z = -\sum_{k=1}^r a_k^{(2)} D_k - 3\sum_{k=r+1}^n a_k^{(1)} D_k + z_0$. For any smooth $g$,
$$[g D_k, X] = \begin{cases} (g - R g) D_k + g a_k & (k \le r), \\ -(R g) D_k + g a_k & (k > r), \end{cases} \qquad [g, X] = -R g.$$
Since $R a_k^{(2)} = 2 a_k^{(2)}$ ($k \le r$) and $R a_k^{(1)} = a_k^{(1)}$ ($k > r$), **every first-order term in $[Z, X] + Z$ cancels identically!** Thus $W = M_{w_0}$ is a pure multiplication operator in $E$, so $w_0 \in U_0$ is a polynomial of total degree $\le 2$ by Ocone's theorem (`ocone_degree_le_two`)!

Computing the scalar $w_0$ explicitly:
$$w_0 = -\sum_{k=1}^r a_k^{(2)} a_k - 3\sum_{k=r+1}^n (a_k^{(1)})^2 + (1 - R) z_0.$$
Substituting $z_0 = \sum_{k=1}^n a_k^2 + \sum_{i=1}^r \partial_i a_i - (R + 2) y_0$ and $y_0 = R\eta + \frac{1}{2}\sum_{k=1}^n \partial_k a_k$, and using $R a_k^{(d)} = d\, a_k^{(d)}$:
- Terms of $x'$-degree $\le 2$: $-4\sum_{k>r}(a_k^{(1)})^2 - \sum_{k \le r}(a_k^{(1)})^2 + (1 - R)\sum_{i \le r} \partial_i a_i + \frac{1}{2}(R - 1)(R + 2)\sum_{k=1}^n \partial_k a_k$.
- Remaining terms:
  $$(R - 1)R(R + 2)\eta - 4\sum_{k=1}^r (a_k^{(2)})^2 - 5\sum_{k=1}^r a_k^{(1)} a_k^{(2)}.$$
Because $(R - 1)R(R + 2)$ acts on homogeneous degree $4$ by $3 \cdot 4 \cdot 6 = 72$ and on homogeneous degree $3$ by $2 \cdot 3 \cdot 5 = 30$, and $-4/72 = -1/18$, $-5/30 = -1/6$, we obtain the exact identity:
$$(R - 1)R(R + 2)\!\left(\eta - \frac{1}{18}\sum_{k=1}^r (a_k^{(2)})^2 - \frac{1}{6}\sum_{k=1}^r a_k^{(1)} a_k^{(2)}\right) = w_0 + P_{\le 2}(x', x''),$$
where the right-hand side has $x'$-degree $\le 2$ (smooth in $x''$).

Let $\psi := \eta - \frac{1}{18}\sum_{k=1}^r (a_k^{(2)})^2 - \frac{1}{6}\sum_{k=1}^r a_k^{(1)} a_k^{(2)}$, and let $\rho(x', x'') := \psi(x', x'') - T_2(\psi)(x', x'')$ where $T_2(\psi)$ is the degree-$\le 2$ Taylor polynomial of $\psi$ in $x'$ at $x' = 0$. Since $(R - 1)R(R + 2)$ kills $x'$-degree $0$ and $1$ and maps $x'$-degree $2$ into $x'$-degree $2$, we have $(R - 1)R(R + 2)\rho = Q_{\le 2}(x', x'')$; comparing Taylor expansions at $x' = 0$ (since $\rho = O(|x'|^3)$) gives $Q_{\le 2} \equiv 0$, so $(R - 1)R(R + 2)\rho \equiv 0$. Along any ray $u(t) := \rho(t x', x'')$ ($u(t) = O(t^3)$):
1. $(t\frac{d}{dt} - 1)(t\frac{d}{dt})(t\frac{d}{dt} + 2) u = 0 \implies t\frac{d}{dt}(t\frac{d}{dt} + 2)u = c_1 t$, which vanishes at $t = 0$ to order $O(t^3)$, forcing $c_1 = 0$;
2. $t\frac{d}{dt}(t\frac{d}{dt} + 2)u = 0 \implies (t\frac{d}{dt} + 2)u = c_2 = 0$;
3. $\frac{d}{dt}(t^2 u) = 0 \implies t^2 u(t) = c_3 = 0 \implies u \equiv 0$.
Thus $\rho \equiv 0$, meaning **$\psi$ is a polynomial of degree $\le 2$ in $x'$ with $C^\infty(x'')$ coefficients!**

Consequently:
$$2\eta - \sum_{j=1}^m h_j^2 = \frac{1}{9}\sum_{k=1}^r (a_k^{(2)})^2 + \frac{1}{3}\sum_{k=1}^r a_k^{(1)} a_k^{(2)} + 2\psi - \sum_{j=1}^m h_j^2 \le \frac{1}{9}\sum_{k=1}^r (a_k^{(2)})^2 - h_{j_0}^2 + \frac{1}{3}\sum_{k=1}^r a_k^{(1)} a_k^{(2)} + 2\psi.$$

Now apply **Theorem 5.1** to $p(x') := (a_1^{(2)}(x', 0), \dots, a_r^{(2)}(x', 0))$, which is smooth, homogeneous of degree $2$, and satisfies $x'\cdot p(x') = 0$. We obtain a unit vector $e_0 \in S^{r-1}$ with $a_k^{(2)}(e_0, 0) = 0$ for all $1 \le k \le r$.

By continuity of $y'' \mapsto a_k^{(2)}(e_0, y'')$, choose $\delta > 0$ such that
$$\frac{1}{9}\sum_{k=1}^r \big(a_k^{(2)}(e_0, y'')\big)^2 \le \frac{\lambda^2}{16} \qquad \text{whenever } |y''| \le \delta.$$
Since $a_k^{(2)}(t e_0 + y', y'') = t^2 a_k^{(2)}(e_0, y'') + O(t)$ uniformly for $|y'| \le 1$, $|y''| \le \delta$, and $h_{j_0}(t e_0 + y', y'') = \frac{\lambda}{2} t^2 + O(t)$ uniformly on the same cylinder, there exists $C > 0$ such that for all $t \ge 1$, $|y'| \le 1$, $|y''| \le \delta$:
$$2\eta(t e_0 + y', y'') - \sum_{j=1}^m h_j(t e_0 + y', y'')^2 \le \left(\frac{\lambda^2}{16} - \frac{\lambda^2}{4}\right) t^4 + C t^3 = -\frac{3\lambda^2}{16} t^4 + C t^3.$$

Finally, for any nonzero $\varphi \in C_c^\infty(\mathbb{R}^n)$, integration by parts gives the **Allegretto–Piepenbrink positivity inequality**:
$$0 \le \int_{\mathbb{R}^n} |\nabla\varphi - \varphi f|^2\,dx = \int_{\mathbb{R}^n} \Big(|\nabla\varphi|^2 + (\mathrm{div}\,f + |f|^2)\varphi^2\Big)\,dx = \int_{\mathbb{R}^n} \Big(|\nabla\varphi|^2 + \big(2\eta - \sum_{j=1}^m h_j^2\big)\varphi^2\Big)\,dx.$$
Choose a nonzero bump $\varphi_0(y', y'') = \chi(y')\zeta(y'') \in C_c^\infty(\mathbb{R}^n)$ supported in $\{|y'| \le 1, |y''| \le \delta\}$, and test on the translates $\varphi_t(x', x'') := \varphi_0(x' - t e_0, x'')$. By translation invariance of Lebesgue measure, $c_0 := \int \varphi_t^2 = \int \varphi_0^2 > 0$ and $c_1 := \int |\nabla\varphi_t|^2 = \int |\nabla\varphi_0|^2$ are independent of $t$, so for all $t \ge 1$:
$$0 \le c_1 + \left(-\frac{3\lambda^2}{16} t^4 + C t^3\right) c_0.$$
Since $\lambda > 0$ and $c_0 > 0$, the right-hand side is strictly negative for sufficiently large $t$, a contradiction. $\square$

---

## Formalization Handoff (Remaining 4 Lean Modules)

The remaining Lean files to complete `weak_mitter_conjecture : WeakMitterConjectureStatement` sit directly on top of `WeakMitter.Polynomiality`:

1. **`WeakMitter/QuadraticReduction.lean`** (~300 lines)
   - Orthogonal + translation pullback automorphism of `SmoothFn n` conjugating `estimationAlgebra` and preserving `Module.Finite ℝ`.
   - From `¬IsAffine (h j₀)` and `ocone_quadratic`, diagonalize `A` via `Matrix.IsHermitian.eigenvectorBasis` (`Mathlib.Analysis.Matrix.Spectrum`), iterate `double_bracket_zakai_mulOp`, Vandermonde-isolate $|\mu_i| = \lambda$, split $+\lambda$ vs $-\lambda$, translate, and square to produce `q(x) = (1/2) ∑_{i < r} x_i^2 ∈ U_0` and `h̃ j₀` with top `x'`-quadratic `(λ/2) ∑_{i < r} x_i^2` ($\lambda > 0$).
2. **`WeakMitter/PoissonObstruction.lean`** (~350 lines)
   - `InSymSpace E d F : Prop := ∃ P, evalDiffOp P ∈ E ∧ diffOpOrder P ≤ d ∧ symbol P d = F`.
   - Lagrange interpolation in `ad_{H_0}` for weight decomposition.
   - Compact maximizer of $F^2$ on $S^{r-1} \times S^{r-1}$ (`IsCompact.exists_isMaxOn`), $\psi(\theta) = (\cos\theta)^w h(\tan\theta)$, proving Lemma 4.1 and Proposition 4.2.
   - Deduce Corollary 4.3 (`a_k = a_k^{(1)}` for $k \ge r$, `a_k = a_k^{(1)} + a_k^{(2)}` for $k < r$ with `∑_{k < r} x_k a_k^{(2)} = 0`).
3. **`WeakMitter/EvenSphereZero.lean`** (~400 lines)
   - Reusable `integral_partialDeriv_eq_zero` for compactly supported $C^1$ functions on `Fin n → ℝ` via `MeasureTheory.volume_preserving_piFinSuccAbove` + `intervalIntegral.integral_deriv_eq_sub`.
   - Equal-dimension Sard (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), local diffeomorphism (`HasStrictFDerivAt.toOpenPartialHomeomorph`), change of variables (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`), bump (`ContDiffBump (0 : ℝ)`), differentiation under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), and Piola/Jacobi identity proving Theorem 5.1.
4. **`WeakMitter/CommutatorContradiction.lean`** (~350 lines) + root theorem in `WeakMitter.lean`
   - Explicit operator formulas for $X, Y, Z, W = [Z, X] + Z$, verifying $W = M_{w_0} \in U_0$.
   - 3-step ray ODE showing $\deg_{x'}(\psi) \le 2$.
   - Apply `EvenSphereZero` to $a'^{(2)}(\cdot, 0)$, Allegretto–Piepenbrink via `integral_partialDeriv_eq_zero`, translate bump along $(t e_0, 0)$ as $t \to \infty$ $\implies$ `False`.

---

## References (Checked)

1. AIM Problem 885, *Must observations be affine in every finite-dimensional Euclidean estimation algebra?*, [MColbrook/AIM](https://github.com/MColbrook/AIM/blob/main/problems/885-must-observations-be-affine-in-every-finite-dimensional-euclidean-estimation-algebra.md) (checked 2026-12-29).
2. X. Jiao, J. Kang, and J. Shi, *Finite-dimensional filter with non-maximal rank*, Communications in Information and Systems 25(4) (2025), 757–785, DOI `10.4310/CIS.260128101407` (Conjecture 4.1).
3. X. Jiao and S. S.-T. Yau, *Weak Form Mitter Conjecture on Nonmaximal Rank Estimation Algebra: State Dimension 4 and Rank 3*, Journal of Systems Science and Complexity 38(1) (2025), 27–78, [PDF](https://jag.math.tsinghua.edu.cn/Publications/Control/466.pdf), DOI `10.1007/s11424-025-4138-z`.
4. J. Chen and S. S.-T. Yau, *Finite-Dimensional Filters with Nonlinear Drift VII: Mitter Conjecture and Structure of $\eta$*, SIAM J. Control Optim. (1997), DOI `10.1137/S0363012994272836`.
5. J. Kang, A. Salmon, and S. S.-T. Yau, *Nonexistence of finite-dimensional estimation algebras on closed smooth manifolds*, [arXiv:2410.08689](https://arxiv.org/html/2410.08689v1) (2024).
6. D. Ocone, *Topics in Nonlinear Filtering Theory*, Ph.D. Thesis, MIT (1980).
