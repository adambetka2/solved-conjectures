# Single-link projection budget

## Statement fixed 26 December 2026

The [Wilson target](wilson_range.md) remains the physical periodic transfer gap up to $\beta=11/5$, with $3/2$ the first requested milestone. The intermediate target in [ProjectionRange](../lean/SquareGap/Range/ProjectionRange.lean) is the same full quantifier pattern through $\beta=643/1000$. This increment over [the angular estimate](angular_error.md) is a test of the [three-link regression](triple_density.md). It is below the larger coupling claims discussed in the Wilson target.

For the conditional square, $x_i$ is the norm of the centered single-link component, $y_{ij}$ is the norm of its projection on link $j$, and $d_{ij}$ bounds that projection divided by $x_i$. Use the three-link regression to bound the norm squared of the projection onto all other links together. Subtract the three single-link contributions when estimating the residual. In [the overlap estimate](projection_overlap.md), let $Y_{ij}$ multiply $y_{ij}^2$ in the resulting savings. Test the final quadratic form with a positive vector $v$. Choose the square completion parameter $\mu_{ij}=d_{ij}v_i/v_j$. For $z$ the common coefficient of the off-diagonal inner products, require
```math
d_{ij}(Y_{ij}v_i^2+Y_{ji}v_j^2)\le z v_i v_j.
```
This makes the remaining interaction nonnegative. Upon multiplying row $i$ by $v_i$, the term $Y_{ji}\mu_{ji}^2v_i^2$ cancels the corresponding cross term exactly. Thus the row gains the full $Y_{ij}d_{ij}^2 v_i^2$ on the diagonal. The proposed check constructs $v$ within Lean by three iterations and tests these inequalities and the four row inequalities directly. Only the interval endpoints and the global scalar parameters come from numerical search.
