# Mitter conjecture for Euclidean estimation algebras

[`WeakMitter.mitter`](lean/WeakMitter/AffineMultipliers.lean#L18) proves that every multiplication operator in a finite-dimensional Euclidean estimation algebra multiplies by an affine function. This is [Jiao, Kang and Shi, Conjecture 2.1, p. 763](https://bimsa.net/doc/publication/15097.pdf#page=7). [`WeakMitter.weak_mitter`](lean/WeakMitter/Observation.lean#L120) proves the assertion for the observation functions in [Conjecture 4.1, p. 770](https://bimsa.net/doc/publication/15097.pdf#page=14).

## Statement

Let $f:\mathbb R^n\to\mathbb R^n$ and $h_j:\mathbb R^n\to\mathbb R$ for $1\le j\le m$ be smooth. On the real vector space $C^\infty(\mathbb R^n)$ set $M_g\varphi=g\varphi$ and

$$
L_0\varphi=\tfrac12\Delta\varphi-f\cdot\nabla\varphi
-(\mathop{\mathrm{div}}f)\varphi-\tfrac12\left(\sum_{j=1}^m h_j^2\right)\varphi .
$$

Let $E$ be the smallest real Lie subalgebra containing $L_0$ and all $M_{h_j}$, with bracket $[A,B]=AB-BA$. If $\dim_{\mathbb R}E<\infty$, then for **every** smooth real $g$ with $M_g\in E$ there are $a\in\mathbb R^n$ and $b\in\mathbb R$ such that

$$
g(x)=a\cdot x+b\qquad\text{for all }x\in\mathbb R^n .
$$

The [operators and weak statement](lean/WeakMitter/Statement.lean) and [strong statement](lean/WeakMitter/Mitter.lean) use all natural dimensions, including the trivial empty cases. The scope is the time-independent Euclidean operator in [equation (3), p. 760](https://bimsa.net/doc/publication/15097.pdf#page=4), with identity diffusion covariance. There are no additional restrictions on rank, growth of the drift or the Wong matrix. A single nonaffine multiplier rules out finite-dimensional closure.

## Lean results

The namespace remains `WeakMitter` to preserve the original imports. The [proof outline](docs/dilation.md) follows the Lean argument.

| Theorem | Statement or role |
|---|---|
| [`mitter`](lean/WeakMitter/AffineMultipliers.lean#L18) | [`MitterConjecture`](lean/WeakMitter/Mitter.lean#L14) |
| [`weak_mitter`](lean/WeakMitter/Observation.lean#L120) | [`WeakMitterConjectureStatement`](lean/WeakMitter/Statement.lean#L173) |
| [`Model.affine_of_observations`](lean/WeakMitter/Reduction.lean#L82) | For each finite-dimensional model, affine observations imply that all of its multipliers are affine. |
| [`mitter_equivalence`](lean/WeakMitter/Reduction.lean#L97) | The two universal conjectures are equivalent. |
| [`Model.observation_affine`](lean/WeakMitter/Observation.lean#L99) | Each observation of a finite-dimensional model is affine. |
| [`Dilation.observation_bound`](lean/WeakMitter/Observation.lean#L34) | A nonempty radial block gives points with $\lVert y\rVert\ge R$, $\lVert z\rVert\le1$ and all $\lvert h_j\rvert\le KR$ for every $R\ge1$. |
| [`Dilation.highest_zero_order`](lean/WeakMitter/HighestOrder.lean#L87) | A highest operator of integral weight at least two has order zero. |
| [`Model.critical_value`](lean/WeakMitter/Critical.lean#L142) | If the commutator with a multiplier is itself multiplication, the resulting function vanishes at critical points of the original multiplier. |
| [`Dilation.linear_radical`](lean/WeakMitter/LinearRadical.lean#L119) | Linear multipliers supported in the radial block belong to the solvable radical. |
| [`Dilation.preserved`](lean/WeakMitter/Transverse.lean#L136) | The transverse operator preserves the order bound one on highest operators of weight one. |

The argument uses the repository's existing [uniqueness of differential operators](lean/WeakMitter/DifferentialAlgebra.lean#L901), [symbol bracket](lean/WeakMitter/DifferentialAlgebra.lean#L1528), [inclusion of the generated algebra](lean/WeakMitter/DifferentialAlgebra.lean#L1734), [uniform order bound](lean/WeakMitter/Polynomiality.lean#L52), [polynomiality](lean/WeakMitter/Polynomiality.lean#L489), [degree bound](lean/WeakMitter/Polynomiality.lean#L790) and [`ocone_quadratic`](lean/WeakMitter/Polynomiality.lean#L855). The earlier [vector-field lemma](lean/WeakMitter/Polynomiality.lean#L1012) and [proposed obstruction](docs/quadratic_obstruction.md) are preserved. The latter is a historical proposal.

## Prior work and verification

[Zixuan He, Theorem 1, 30 November 2026](https://worldresearchstate.com/research/papers/WRS-P000292/v/1/paper.pdf#page=2) gives an earlier argument for the observation case, also listed as [problem 885](https://github.com/MColbrook/AIM/blob/main/problems/885-must-observations-be-affine-in-every-finite-dimensional-euclidean-estimation-algebra.md). The implication from affine observations to affine multipliers is proved separately in [`Model.affine_of_observations`](lean/WeakMitter/Reduction.lean#L82). See the [literature comparison and statement reviews](docs/research.md). No priority claim is made.

From the repository root, with the pinned dependencies available, run

```sh
lake build WeakMitter
lake env lean --stdin <<'LEAN'
import WeakMitter
#print axioms WeakMitter.mitter
#print axioms WeakMitter.weak_mitter
#print axioms WeakMitter.mitter_equivalence
LEAN
```

All three use only `propext`, `Classical.choice` and `Quot.sound`. The [verification record](docs/verification.md) gives the full `mitter` target, the export and the four kernel checks, including how to reproduce them when the host prevents a nested sandbox.
