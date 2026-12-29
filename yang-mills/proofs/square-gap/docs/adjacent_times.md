# Adjacent time lengths

## Statement fixed 26 December 2026

Keep the [physical Wilson gap](wilson_range.md) and [thermal ratio](thermal_ratio.md). For $k$ a positive integer and $\beta\ge0$, let $Z$ be the original Wilson partition function. Suppose
```math
4\log Z(4k,4k,4k,3k)-3\log Z(4k,4k,4k,4k)\le3/250.
```
Prove that $2\log Z(6k,6k,6k,3k)-\log Z(6k,6k,6k,6k)\le1/24$ and hence that for any positive time unit there is a uniform positive physical gap for all integer spatial sides at least $5760 k$. The [Lean statements](../lean/SquareGap/Range/AdjacentTest.lean) include no assumption on smaller or larger boxes.

At $k=1$ the two systems have 192 and 256 sites. This would allow an initial test with time three on smaller spatial sections than the preceding $6^3$ criterion. The open input is the estimate of the two partition functions. The approach is to combine axis exchange with a bound on the fourth spectral moment in terms of the third.

## Derivation

Write $\theta(t)=\log(1+\sum_{j>0} r_j^t)$ for the excitation part at fixed spatial sizes. Set $x=\theta(3k)$ and $y=\theta(4k)$. The extensive terms in the hypothesis cancel, leaving $4x-3y$. Since $0\le y\le x$, any upper bound $K$ on this difference bounds $x$ too. If $x\le B\le1/8$, put $L=1+B/2+B^2/5$. Then $\sum r_j^{3k}\le Lx$. If $L^4 B\le d^3$, each $r_j^k\le d/L$, so $y\le dx$. This improves the bound on $x$ to $K/(4-3d)$ for $3d<4$.

Change one spatial side from $4k$ to $6k$, with the other two fixed. Denote the thermal terms by $X(n,t)$ for that side $n$ and time $t$. Axis exchange gives
```math
4X(6k,3k)-3X(6k,4k)
=6X(4k,3k)+4X(3k,6k)-6X(3k,4k)-3X(4k,6k).
```
The last three terms sum to a nonpositive number by monotonicity in time. Hence the next $K$ can be taken to be six times the previous bound on $x$.

[ThermalMoments](../lean/SquareGap/Range/ThermalMoments.lean) applies the estimate twice per row, initially with $B=K$, then with the intermediate bound.

| Spatial sides in units of $k$ | $K$ | First $d$ | Intermediate bound | Second $d$ | Bound on $x$ |
|---|---:|---:|---:|---:|---:|
| 4, 4, 4 | 0.012 | 0.231 | 0.00364 | 0.155 | 0.0034 |
| 6, 4, 4 | 0.0204 | 0.278 | 0.00645 | 0.188 | 0.00595 |
| 6, 6, 4 | 0.0357 | 0.338 | 0.012 | 0.231 | 0.0108 |
| 6, 6, 6 | 0.0648 | 0.420 | 0.0237 | 0.292 | $1/48$ |

The final doubled-time defect is at most twice the last entry. This proves `adjacent_test`. Applying the previous [gap criterion](thermal_ratio.md) gives `adjacent_gap`. These are conditional statements for every nonnegative coupling. No particular starting ratio is assumed as a theorem.
