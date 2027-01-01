# Infinitesimal inversion, local openness and lifting

**Full result.** [The proof for all dimensions](../../solved/gromov-42-infinitesimal-inversion/PROOF.md) gives `Gromov.Curved.conjecture42` with the [original statement](../gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean). For every $q>n(n+1)/2$, `Gromov.Curved.infinitesimal_inversion` and `Gromov.CurvedNonlinear.nonlinear_inversion` also cover $n=0$. Theorems 2–4 below describe the earlier dimension and target reductions.

[Gromov, item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks whether, for $q>s_n=n(n+1)/2$ and any metric $h$ on the target $N^q$, the operator $`X\mapsto X^*h`$ is infinitesimally invertible on a generic set of maps $M^n\to N^q$, and what follows for the nonlinear operator.

Throughout, $M$ and $N$ are nonempty smooth Hausdorff second-countable manifolds of dimensions $n\ge1$ and $q>s_n$, and $h$ is a smooth nondegenerate symmetric tensor on $N$ of any signature. Write $\mathrm{Case}(n,q)$ for the [case statement](../gromov-42-curved-targets/lean/Gromov/Curved/SurfaceManifold.lean). For all such $M$, $N$, $h$ there is a set $U$ of smooth maps $M\to N$, open and dense in the strong Whitney topology, and a differential operator of finite order, smooth in a jet of $X$ and linear in a jet of $g$, which inverts the linearization of $`X\mapsto X^*h`$ at every $X\in U$.

**Theorem 1 (openness and lifting).** If $\mathrm{Case}(n,q)$ holds, then for all $M$, $N$, $h$ as above there is such a set $U$ on which, in addition:

1. the map $`X\mapsto X^*h`$ is locally open: for $X\in U$ and every neighborhood $V$ of $X$ there is a neighborhood $W$ of $`X^*h`$ such that every smooth symmetric tensor $g\in W$ equals $`Y^*h`$ for some $Y\in U\cap V$;
2. short parametric homotopies lift: for a compact Hausdorff parameter space $P$, a family $X_p\in U$ solving $`X_p^*h=g`$, and a homotopy $H_{t,p}$ solving the equation on an open $V\supset K$ with $K$ compact and $H_{0,p}=X_p$ on $V$, there are $\varepsilon>0$, an open $W$ with $K\subset W\subset V$, a compact $D\subset V$ and a family $Y_{t,p}\in U$ solving $`Y_{t,p}^*h=g`$ on all of $M$ with $Y_{0,p}=X_p$, $Y_{t,p}=X_p$ outside $D$, and $Y_{t,p}=H_{t,p}$ on $W$ for $t\le\varepsilon$. A constant homotopy lifts to the constant family.

**Theorem 2 (dimension pairs).** Put $r=q-s_n$. For every $r>0$ and $0< n<3(r+3)$ the linear and nonlinear conclusions hold. This includes $(11,67)$ at the first positive excess. (`case42_nullity_two`, `nonlinear_case42_nullity_two`)

**Theorem 3 (earlier reduction).** Gromov's statement holds for all $n\ge1$, $q>s_n$ if and only if $\mathrm{Case}(n,q)$ holds for every $r>0$ and $3(r+3)\le n$. The first such pair is $(12,79)$. (`conjecture42_iff_higher_nullity`)

**Theorem 4 (compact analytic targets).** If $N$ is compact and every point of $N$ has a chart in which $h$ is real analytic at that point, the conclusion of Theorem 1 holds for every $n\ge1$ and $q>s_n$.

## Proof in all dimensions

Take a maximal differential system of adjoint equations subject to failure at the prescribed prime. [Taylor contraction](docs/bracket_position.md) excludes nonzero involutive conormal directions, forcing the support to be stationary. It also forces [finite rank](docs/stationary_frame.md) at the generic point of this support.

A [weighted basis and a trace identity](docs/weighted_frame.md) produce a nonzero characteristic direction from this finite system after specialization. Its entire ray has involutive ideal, contradicting the same exclusion. This proves `no_bad_prime` without a restriction on nullity. The universal finite tests and manifold construction yield `case42`. Combining this theorem with Theorem 1 gives `nonlinear42`. The zero-dimensional case uses the order-zero inverse.

The [lifting argument](docs/lifting_estimates.md) gives the analytic estimates for Theorem 1 and the earlier dimension reductions. It includes the [auxiliary results](docs/lifting_estimates.md#further-results) and the [module index](docs/lifting_estimates.md#lean).

## Lean

See the [statement](lean/Gromov/CurvedNonlinear/Statement.lean), [library root](lean/Gromov/CurvedNonlinear.lean) and [axiom reports](lean/Gromov/CurvedNonlinear/Audit.lean). Run `sh scripts/verify.sh nonlinear` from the repository root.
