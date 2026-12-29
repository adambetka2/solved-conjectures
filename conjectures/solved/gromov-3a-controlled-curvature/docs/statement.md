# The coefficient in Gromov 3.A

Locked on 28 December 2026 before the proof.

## Source and target

[Gromov, Isometric Immersions with Controlled Curvatures, JAMR 1 (2023), pp. 11–12, §3.A](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=14). The [preprint](https://arxiv.org/pdf/2212.06122) uses the same indices.

Put $s_m=m(m+1)/2$ and $b_m=\sqrt{3m/(m+2)}$. Fix the error function $\Delta$ used in §2.A. For every $m,N$ with $N\ge s_m+1$, every smooth compact Riemannian $X^m$, every complete smooth Riemannian $Y^N$, and every smooth $f_0:X\to Y$ with $`g-f_0^*h`$ positive definite, choose smooth isometric immersions $f_\delta$ for **all** $\delta>0$ with

```math
d_Y(f_\delta(x),f_0(x))\le\delta\quad(x\in X),\qquad
\limsup_{\delta\downarrow0}\delta\,\mathrm{curv}(f_\delta)\le b_m+\Delta(m,N).
```

For $N\ge s_m+m$ the same maps must be $m$-subfree. No continuity of the choice in $\delta$ is required. The asymptotic inequality means that for every positive tolerance, the bound with that tolerance added to the coefficient holds for all sufficiently small positive radii. Curvature uses the target acceleration along unit source geodesics. The image may have self intersections. Manifolds are without boundary as in the unqualified statement. Extended distances allow disconnected targets.

## Quantifiers about the error

[§2.A, p. 8](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699#page=10) uses $N$ circles of radius $1/\sqrt N$ in $\mathbb R^{2N}$ and asks for an invariant $m$-subtorus when $1\le m^2/2\le N$. Its curvature must be at most $b_m+\Delta(m,N)$. The error is universally bounded and vanishes for $N\ge8(m^2+m)$. There is no formula selecting a unique value at $(2,4)$. Footnote 13 makes further guesses. They are not hypotheses. In §3.A the same second index is the dimension of $Y$. The floor of half that dimension occurs separately in §2.C.

An invariant closed subtorus has a tangent plane with an integral basis after clearing denominators. Conversely, an integer frequency matrix of full real rank maps a torus onto such a subtorus, possibly with finite kernel. For frequency vector $w$ in that plane the squared curvature quotient is $N\sum w_i^4/(\sum w_i^2)^2$ by [Gromov, §§2.1, 3.A–B](https://arxiv.org/pdf/2210.13256#page=14). The closed-subtorus interpretation matters for exact attainment. Taking an infimum allows arbitrarily small losses.

We keep the following questions distinct throughout.

* For a given function $\Delta$, does the conclusion of §3.A hold?
* Can an achieved bound from §2.A always be used unchanged at the same pair of indices? What if one uses the infimum of those bounds?
* Is there one bounded function, vanishing in the stated range, satisfying both exact §2.A and §3.A?
* Does some bounded function with that vanishing range give §3.A on its own? This last existence question allows increasing the coefficient at low dimension. An obstruction for a particular coefficient cannot alone answer it.

The term “finite order” in the recursive definition on p. 11 is informal. Record the pole convention in the Lean definition and isolate the curvature-only conclusion so that a negative result there is independent of every convention on subfreedom.

## Status and strategy

The cited results do not settle the claimed dimension and coefficient together. In particular, [the smooth surface theorem](https://github.com/openai/math/blob/main/lean/docs/333.md) gives existence for $Y=\mathbb R^4$. It does not prescribe a distance to an input map or a curvature coefficient. A solution of 3.A would give smooth global existence by using a constant map, with quantitative control at the strict infinitesimal-inversion threshold.

Use [item 42](../../../solved/gromov-42-infinitesimal-inversion/PROOF.md) to correct approximate metrics inside chart windows that control two derivatives. Test the cost of the correction at the first surface dimension. For a constant map from the flat two-torus to four-space, the radial Hessian at a farthest point and the flat Gauss identity constrain two scalar shape operators. Compare the resulting necessary coefficient with the four-circle design. Independently test the exact attainment language of §2.A using rational tangent planes.
