# A single thermal ratio

## Statement fixed 26 December 2026

Keep [the same Wilson operator and coupling goals](wilson_range.md). As an intermediate criterion, set
```math
f(t)=2\log Z(2t,2t,2t,t)-\log Z(2t,2t,2t,2t).
```
For $\beta\ge0$ and integer $t\ge3$ with $f(t)\le1/24$, find an integer $s$ between $t$ and $640t$ with $2\log Z(3s,3s,3s,s)-\log Z(3s,3s,3s,2s)\le1/1000$, and prove the physical gap for every $n\ge1920t$. The two Lean statements are [ShortBoxTest and ShortBoxGap](../lean/SquareGap/Range/BoxTest.lean). Neither assumes a correlation bound. Neither supplies the initial estimate at a particular $\beta$.

## Motivation

[Cube doubling](../../cube-doubling/PROOF.md) uses all four directions at once in the initial inequality $16\log Z(t^4)-\log Z((2t)^4)\le1/70$. The last of its four nonnegative contributions is $f(t)$. The [12 December archive](https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/spatial-perimeter67-2026-12-12) also uses purity and changes the lengths of the axes. That approach includes a finite sequence of numerical comparisons. This criterion is designed to follow from one analytic estimate for all steps. No novelty is claimed for a purity test. The open part is a starting inequality strong enough for the [requested couplings](wilson_range.md).

Use the trace formula to bound the excited part after increasing each spatial length by a factor $g$ between $6/5$ and $4/3$. Increasing time by the same factor raises an upper bound on the sum of excited eigenvalue ratios to the power $g$. Use convexity to cover the continuous interval with its two endpoints.

## Derivation

Write $\theta(t)=\log(1+\sum_{j>0} r_j^t)$ at fixed spatial sides, with $r_j=\lambda_j/\lambda_0$. Positivity and the trace formula give
```math
2\theta(t)-(\exp\theta(t)-1)^2\ \le\ 2\theta(t)-\theta(2t)\ =\ f(t),\qquad \theta(t)\le f(t)
```
when the spatial sides are all $2t$. On this range the left side is increasing, and $f(t)\le1/24$ yields $\theta(t)\le q=211/10000$.

For a new integer $u=\lceil 6t/5\rceil$, write $d=u/t$. Then $6/5\le d\le4/3$ for all $t\ge3$. First keep time at $t$ and change the three spatial sides from $2t$ to $2u$, one at a time. If $x,y$ denote the thermal terms before and after a stretch, axis exchange and monotonicity in time give
```math
2y-(e^y-1)^2 \le 2y-\theta_{\rm new}(2t)\le 2d x,\qquad y\le 2d x.
```
This gives $y\le k d x$ with successive values $k=1.015,1.021,1.029$. Bounding the exponential after the last stretch gives [the spatial estimate](../lean/SquareGap/Range/ThermalCost.lean)
```math
\exp\theta_{2u,2u,2u}(t)-1\le 1.096d^3\theta_{2t,2t,2t}(t).
```

Next change time to $u$. If $\sum r_j^t\le B$ then $\sum r_j^u\le B^d$. For $B=1.096d^3q$, the function $d\log B$ is convex. Two rational inequalities after taking powers 5 and 3 give $B^d\le0.995q$ at the endpoints and hence everywhere on the interval. This proves [the induction step](../lean/SquareGap/Range/ThermalScale.lean) for
```math
\theta_{2t,2t,2t}(t)\le q \exp\bigl(0.015(1-t/t_0)\bigr),
```
where $t_0$ is the initial size. [Stop](../lean/SquareGap/Range/ThermalIteration.lean) at the first $s\ge480t_0$. Then $s\le640t_0$, the right side is at most $1/54000$, and the existing axis growth estimate gives a factor at most 3 per spatial side on passage to $3s$. This is sufficient for the defect criterion. The proof uses the existing transfer operator and treats every integer spatial side $n\ge1920t_0$.

The theorems are `Results.YMSquareBound.Range.short_box_test` and `Results.YMSquareBound.Range.short_box_gap`. Their only axioms are propext, Classical.choice and Quot.sound. This sufficient condition does not give a new coupling endpoint by itself.
