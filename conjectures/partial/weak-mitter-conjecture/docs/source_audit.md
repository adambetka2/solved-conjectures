# Primary Source and Statement Audit: Weak Mitter Conjecture

## Primary sources checked

1. **AIM Problem 885**, *Must observations be affine in every finite-dimensional Euclidean estimation algebra?*
   Source fetched verbatim: `https://github.com/MColbrook/AIM/blob/main/problems/885-must-observations-be-affine-in-every-finite-dimensional-euclidean-estimation-algebra.md` (status `PARTIAL`, last checked 2026-10-30).
2. **Xiaopei Jiao, Jiayi Kang, and Ji Shi**, *Finite-dimensional filter with non-maximal rank*, Communications in Information and Systems 25(4) (2025), 757–785, DOI `10.4310/CIS.260128101407` (Conjecture 4.1; referenced in AIM #885).
3. **Xiaopei Jiao and Stephen Shing-Toung Yau**, *Weak Form Mitter Conjecture on Nonmaximal Rank Estimation Algebra: State Dimension 4 and Rank 3*, Journal of Systems Science and Complexity 38(1) (2025), 27–78, DOI `10.1007/s11424-025-4138-z` (`https://jag.math.tsinghua.edu.cn/Publications/Control/466.pdf`).
4. **Jie Chen and Stephen S.-T. Yau**, *Finite-Dimensional Filters with Nonlinear Drift VII: Mitter Conjecture and Structure of $\eta$*, SIAM Journal on Control and Optimization (1997), DOI `10.1137/S0363012994272836` (maximal-rank case).
5. **Jiayi Kang, Andrew Salmon, and Stephen Shing-Toung Yau**, *Nonexistence of finite-dimensional estimation algebras on closed smooth manifolds*, arXiv:2410.08689 (2024) (`https://arxiv.org/html/2410.08689v1`, Remark 11 citing Ocone 1980 Theorem 5.3).
6. **Daniel Ocone**, *Topics in Nonlinear Filtering Theory*, Ph.D. Thesis, MIT (1980) (referenced via Kang–Salmon–Yau 2024 and Yau–Hu / Jiao–Yau).

## Quantifier-by-quantifier audit of [`WeakMitter.WeakMitterConjectureStatement`](../lean/WeakMitter/Statement.lean)

Source problem statement (AIM #885):

> Let $n, m \ge 1$, and let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $h = (h_1, \dots, h_m) : \mathbb{R}^n \to \mathbb{R}^m$ be real smooth functions. On the real vector space $C^\infty(\mathbb{R}^n; \mathbb{R})$ define
> $$L_0 \varphi = \frac{1}{2}\Delta\varphi - \sum_{i=1}^n f_i \partial_i \varphi - (\mathrm{div}\,f)\varphi - \frac{1}{2}\sum_{j=1}^m h_j^2 \varphi, \qquad M_{h_j}\varphi = h_j \varphi.$$
> Let $E$ be the smallest real vector space of differential operators containing $L_0, M_{h_1}, \dots, M_{h_m}$ and closed under $[A, B] = AB - BA$.
> If $E$ is finite-dimensional over $\mathbb{R}$, must every $h_j$ be affine on $\mathbb{R}^n$? Equivalently, must $h_j(x) = a_j \cdot x + b_j$ for constant $a_j \in \mathbb{R}^n$ and $b_j \in \mathbb{R}$?

Lean translation in [`Statement.lean`](../lean/WeakMitter/Statement.lean):

| Source component | Lean definition | Match check |
|---|---|---|
| $n, m \ge 1$ | `∀ (n m : ℕ)` | Slightly stronger: covers all `n, m : ℕ` (including `n = 0` or `m = 0`, where the conclusion holds vacuously or trivially). |
| Real smooth space $C^\infty(\mathbb{R}^n; \mathbb{R})$ | `SmoothFn n : Submodule ℝ ((Fin n → ℝ) → ℝ)` with carrier `{φ \| ContDiff ℝ (∞ : WithTop ℕ∞) φ}` | Exact: `(∞ : WithTop ℕ∞)` is genuine $C^\infty$ smoothness in Mathlib (NOT `⊤ : WithTop ℕ∞`, which denotes $C^\omega$ real-analyticity). |
| Smooth drift $f : \mathbb{R}^n \to \mathbb{R}^n$ | `(f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)` | Exact. |
| Smooth observations $h_1, \dots, h_m : \mathbb{R}^n \to \mathbb{R}$ | `(h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))` | Exact. |
| $\partial_i \varphi$, $\Delta\varphi$, $\mathrm{div}\,f$ | `partialDeriv i φ x = fderiv ℝ φ x (Pi.single i 1)`, `laplacian φ x = ∑ i, partialDeriv i (partialDeriv i φ) x`, `divergence f x = ∑ i, partialDeriv i (fun y => f y i) x` | Exact coordinate partial derivatives, Euclidean Laplacian, and Euclidean divergence. |
| $L_0$ | `zakaiOp f hf h hh : Module.End ℝ (SmoothFn n)` with `(1/2) * laplacian φ - ∑ f_i ∂_i φ - (div f) φ - (1/2) * (∑ h_j^2) φ` | Exact sign and factor match to AIM #885. |
| $M_{h_j}$ | `mulOp (h j) (hh j) : Module.End ℝ (SmoothFn n)` | Exact multiplication operator. |
| Commutator $[A, B] = AB - BA$ | `instLieRingEndSmoothFn` via `LieRing.ofAssociativeRing` on `Module.End ℝ (SmoothFn n)` | Exact: `⁅A, B⁆ = A * B - B * A = A.comp B - B.comp A`. |
| Estimation algebra $E$ | `estimationAlgebra f hf h hh = LieSubalgebra.lieSpan ℝ (Module.End ℝ (SmoothFn n)) ({zakaiOp ...} ∪ Set.range (fun j => mulOp (h j) (hh j)))` | Exact: smallest real Lie subalgebra of `Module.End ℝ (SmoothFn n)` containing `L₀` and all `M_{h_j}`. Because every generator is a differential operator and differential operators form a Lie subalgebra (`estimationAlgebra_le_diffOpSubalgebra`), this coincides identically with the smallest Lie subalgebra of differential operators. |
| $\dim_{\mathbb{R}} E < \infty$ | `Module.Finite ℝ (estimationAlgebra f hf h hh)` | Exact: in Mathlib, a real vector space is finite-dimensional iff it is `Module.Finite ℝ`. |
| $h_j$ affine on $\mathbb{R}^n$ | `IsAffine (h j) := ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x, h j x = (∑ i, a i * x i) + b` | Exact: $h_j(x) = a_j \cdot x + b_j$. |
| Extra hypotheses | None | Exact: no rank, observability, gradient-drift, polynomial-coefficient, or constant-Wong-matrix assumptions. |
