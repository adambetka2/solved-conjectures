# Weak Mitter conjecture for Euclidean estimation algebras

**Partial result.** The [question](https://github.com/MColbrook/AIM/blob/main/problems/885-must-observations-be-affine-in-every-finite-dimensional-euclidean-estimation-algebra.md) asks whether finite dimensionality forces affine observations. [`ocone_quadratic`](lean/WeakMitter/Polynomiality.lean) gives degree at most two. The remaining issue is to exclude a nonzero quadratic part.

## Problem Statement

Let $n, m \ge 1$ (the Lean statement quantifies over all $n, m : \mathbb{N}$), and let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $h = (h_1, \dots, h_m) : \mathbb{R}^n \to \mathbb{R}^m$ be real $C^\infty$ functions. On the real vector space $C^\infty(\mathbb{R}^n; \mathbb{R})$ define the Stratonovich Zakai operator and observation multiplication operators
$$L_0 \varphi = \frac{1}{2}\Delta \varphi - \sum_{i=1}^n f_i \partial_i \varphi - (\mathrm{div}\,f)\varphi - \frac{1}{2}\sum_{j=1}^m h_j^2 \varphi, \qquad M_{h_j}\varphi = h_j \varphi.$$
Let $E$ be the smallest real Lie subalgebra of differential operators on $C^\infty(\mathbb{R}^n; \mathbb{R})$ containing $L_0, M_{h_1}, \dots, M_{h_m}$ under $[A, B] = AB - BA$.

**Conjecture.** *If $\dim_{\mathbb{R}} E < \infty$, then every $h_j$ is affine on $\mathbb{R}^n$: there exist $a_j \in \mathbb{R}^n$ and $b_j \in \mathbb{R}$ such that $h_j(x) = a_j \cdot x + b_j$ for all $x \in \mathbb{R}^n$.*

No rank, observability, gradient-drift, polynomial-coefficient, or constant-Wong-matrix assumption is imposed.

## Lean results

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

Run `lake build WeakMitter`. To inspect the main reduction, import `WeakMitter` and run `#print axioms WeakMitter.ocone_quadratic`.

## Remaining step

The degree bound still allows a nonzero quadratic part. The [proposed obstruction](docs/quadratic_obstruction.md) uses commutators and a positivity argument to exclude it. That argument remains unverified.
