# Gromov 75 · Conformal decompositions and weighted pullbacks

**Partial result.** The [local and manifold statements](lean/ConformalDecomposition/Statement.lean) encode the proposed decompositions and openness questions from [Gromov, pp. 49–50 and 68](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf). The local predicates assume a symmetric smooth field that is positive definite at the base point.

For an assignment of weights to coordinates, let $\Phi(X)$ be the sum of the rank-one forms $w_r^2\,dz_r\otimes dz_r$, with weight one on unassigned coordinates. [`sqOp`](lean/ConformalDecomposition/SquaredWeights.lean) realizes this map as a first-order nonlinear operator.

Suppose $D\Phi(X)V=h-\Phi(X)$ near $x$. Assume the regularity hypotheses of [`sqPhi_step_bound`](lean/ConformalDecomposition/SquaredWeights.lean), and let $B,C,D$ control derivatives through order $k+1$ at $x$ of $X,Y,V-Y$ respectively, with $C\le 1$. For $d$ summands the residual $h-\Phi(X+Y)$ has control through order $k$ at most
$$
11d\,2^{3k}\max(B,1)^3(D+C^2).
$$
The proof separates the linear error $D\Phi(X)(V-Y)$ from the quadratic and higher terms in $Y$.

Run `lake build +ConformalDecomposition.SquaredWeights`. Import `ConformalDecomposition.SquaredWeights` and check `#print axioms ConformalDecomposition.sqPhi_step_bound`.

## Open steps

The estimate assumes a solution of the linearized equation. Constructing the required right inverse and proving nonlinear openness remain separate tasks. The [manifold argument](docs/manifold_openness_plan.md) is a proposal. The full library still fails at `contDiff_rescaleMap` in [WeightedOp.lean](lean/ConformalDecomposition/WeightedOp.lean). The downstream realization and three-dimensional decomposition arguments remain unchecked.
