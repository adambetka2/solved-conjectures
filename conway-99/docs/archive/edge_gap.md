# One-sided edge test

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every finite simple graph with Mathlib parameters $99,14,1,2$ and no symmetry assumptions, improve $k\le11$ for the [rational edge kernel](square_correspondence.md). By the [period identity](../../lean/Conway99/BalancedPeriods.lean) $b+2k=67+p+p_0+s$, each unit removed from $k$ raises the lower bound on the balanced dimension $b$ by two. Here $s$ is the dimension of `silent`, written $\kappa$ in other notes.

The [triangle energy](triangle_energy.md) bounds $k$ by a squared norm. The change here is to insert a positive factor that is large on the kernel.

## Operators

Work on the 693 edges. Let $h$ join opposite edges of a square, $\tau$ join edges of a common triangle, and $N$ be the vertex and edge incidence matrix. Then $h$ is the adjacency matrix of a 12-regular graph, so $12-h\ge0$. A weight $w$ in the edge kernel satisfies
```math
hw=-11w,\qquad \tau w=-w,\qquad Nw=0 .
```
It lies near the lower end of the spectrum, where $12-h$ equals $23$. The operator
```math
B=16h^2-24h-124+16\,\tau h+20\,h\tau+N^t(3A-6)N
```
has $Bw=B^tw=2472w$. For the orthogonal projection $\Pi$ onto the kernel, positivity of $\mathop{\mathrm{tr}}\big((B^t-2472\Pi)(12-h)(B^t-2472\Pi)^t\big)$ gives the [weighted multiplicity bound](../../lean/Conway99/WeightedMultiplicity.lean)
```math
23\cdot2472^2\,k\le\mathop{\mathrm{tr}}\big(B^t(12-h)B\big).
```

## Trace

The relations
```math
\tau^2=2+\tau,\quad Nh=AN-N\tau,\quad NN^t=14+A,\quad N\tau N^t=14+3A
```
reduce the right side to traces of words. Put $\mu=\mathop{\mathrm{tr}}h^3$ and $\theta=\mathop{\mathrm{tr}}\tau h^3$. These are one quarter of the [prism return and bend masses](triangle_energy.md). Also $\mathop{\mathrm{tr}}\tau h\tau h=2\mu$, and $\mathop{\mathrm{tr}}h$, $\mathop{\mathrm{tr}}\tau h$, $\mathop{\mathrm{tr}}\tau h^2$ vanish. The [words in $`h,\tau`$](../../lean/Conway99/EdgeWords.lean) and the [star terms](../../lean/Conway99/EdgeStars.lean) add up to
```math
\begin{aligned}
\mathop{\mathrm{tr}}\big(B^t(12-h)B\big)={}&3840\mathop{\mathrm{tr}}h^4-256\mathop{\mathrm{tr}}h^5-1152\mathop{\mathrm{tr}}\tau h^4-896\mathop{\mathrm{tr}}h^2\tau h\tau\\
&+8832\mu+15152\theta-225888\cdot693 .
\end{aligned}
```
The fifth moment enters with a negative sign, so a lower bound suffices. The [moment estimates](../../lean/Conway99/EdgeMoments.lean) are
```math
\mathop{\mathrm{tr}}h^4\le576\cdot693+5\mu+\theta,\qquad \mu+\theta\le12\cdot693,\qquad \mathop{\mathrm{tr}}h^5\ge35\mu .
```
The first two restate `third_energy` and `turn_budget`. For the third, let $K=h^2-12$, which has nonnegative entries. If $a,b$ are opposite, each of the eleven other neighbors $d$ of $b$ has $K_{ad}\ge1$ through $b$, so $Kh\ge11h$ entrywise. Pairing with $K$ gives $\mathop{\mathrm{tr}}h^5-24\mu\ge11\mu$. The two remaining words are traces of nonnegative matrices. Hence
```math
\mathop{\mathrm{tr}}\big(B^t(12-h)B\big)\le693\cdot2214816=1534867488 .
```

## Consequences

`edge_gap` and `edge_ten` give $k\le10$. The bound on $k$ before rounding is about $10.92$. With `distant_upper` from the [contact energy](contact_energy.md) work, `edge_gap_bounds` reads
```math
47+s\le b\le848+s,\qquad b\le858,\qquad 288\le m .
```
The intervals remain compatible with existence. Even $k=0$ would only give $b\ge67+s$.

## Limits of the test

Numerical optimization over operators built from $h,\tau$ and the star terms, using these moment facts and entrywise nonnegativity of nonbacktracking walks, gave about $10.9$ in two solvers. This was a floating-point search outside Lean. It suggests that $k\le9$ needs a further local fact. In the same search a hypothetical bound $\mathop{\mathrm{tr}}h^4\le520\cdot693$ gave about $9.5$, which would suffice.

## Verification

Run `lake build +Conway99.EdgeGap`. The axiom lists of `edge_gap`, `edge_ten` and `edge_gap_bounds` contain only `propext`, `Classical.choice` and `Quot.sound`.

The three statements passed a blind statement review. Afterwards the constant in `edge_gap` was lowered from 1534927824 to 1534867488. The joint export of the final version passed `leanchecker-paranoid --from-export`. No search of prior work was made for this estimate, so priority is unchecked.
