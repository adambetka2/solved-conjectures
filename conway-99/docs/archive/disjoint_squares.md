# Disjoint squares

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked graph statement](../../lean/Conway99/TransportEnergy.lean) unchanged. On the [balanced space](square_correspondence.md) over the rationals aim for $b\le150$ for every graph satisfying the Mathlib parameters $99,14,1,2$. This is an upper bound target. It would leave a gap to $45+\kappa$.

The [fourth moment calculation](contact_energy.md) reserves 112 units for the entries of the defect off the nonedges. Test whether disjoint squares force at least another 100. Start from ordered matches across a fixed diagonal and deduct possible cancellations before summing the remaining squared entries. The [limit on that test](../../lean/Conway99/RankLimits.lean) still requires a different estimate for the target of 150.

## Ordered pairs

Use the notation of the [contact energy calculation](contact_energy.md). For $s=xuyv$ let $D$ be its impulse and $R=L(TD)-DJ-JD$. Write $X=N(x)\setminus N[y]$, $Y=N(y)\setminus N[x]$, where brackets denote closed neighborhoods. Both sets have size twelve. A tip in $X$ is adjacent to a common neighbor of $x,y$. There are two tips on each side.

For $a\in X$, $b\in Y$, take the positive part of one minus the following costs, zero elsewhere.

* Subtract one if $a,b$ are adjacent and one if they are both tips.
* Subtract one if some square $aibj$ has $i\sim u$, $j\sim v$ with $i,j\ne x$.
* For distinct nonadjacent $a,b$, subtract $(\Lambda_{xy}A)_{ab}$.
* Subtract three quarters of $f=|N(x)\cap N(a)\cap N(b)|+|N(y)\cap N(a)\cap N(b)|$.

The [adjacency and link counts](../../lean/Conway99/DistantPairs.lean) each cost at most 22. For the link count, each link neighbor of $a$ already has one common neighbor with $y$ adjacent to $a$. Only one other common neighbor can contribute. The [crossing cost](../../lean/Conway99/DistantConflicts.lean) is at most 10 since the two alternative common neighbors are unique and neither tip can contribute. Both tips together cost at most four ordered pairs. Finally the two parts of $f$ each sum to at most 22 by the unique triangle on $xa$ or $yb$. The [weight](../../lean/Conway99/DistantWeight.lean) therefore has mass at least
```math
 144-22-4-10-22-\tfrac34(22+22)=53 .
```

## Squared entries

For any positive weight the square $aibj$ is disjoint from $s$. The [defect identity](../../lean/Conway99/DistantDefect.lean) is
```math
 2R=24D+2LD+2ADA-L(\Lambda_{xy}+\Lambda_{yx}-\Lambda_{uv}-\Lambda_{vu}).
```
The positive weight implies $`(ADA)_{ab}=1`$ and both $`L\Lambda_{xy}`$ and $L\Lambda_{yx}$ vanish at $ab$. At $ij$, $`(ADA)_{ij}\ge0`$ and the two subtracted terms sum to at most $f$. Thus $`R_{ab}\ge1`$ and $2R_{ij}\ge-f$. Since $f=0$ or $1$, [the weight is at most](../../lean/Conway99/DistantCorner.lean) $(R_{ab}+R_{ij})^2$.

Now add the weight with the roles of the diagonals exchanged and call the sum $W$. If a weight is positive, neither its reverse nor a weight on the opposite diagonal can be positive. The [exclusion and summation](../../lean/Conway99/DistantOverlap.lean) give
```math
 W_{ab}+W_{ba}+W_{ij}+W_{ji}\le(R_{ab}+R_{ij})^2.
```
After division by four the left side is the $ab$ entry of $(W+W^t)/2-PW$. The sum of those entries is the sum of $W$, at least 106. This is disjoint from the diagonal and edge contribution of 112.

## Consequence

The [projection and rank estimates](../../lean/Conway99/DistantRank.lean) yield
```math
 \|(I-P)R\|_F^2\ge218,\qquad \ell(D)\ge693/2,\qquad
 \mathop{\mathrm{rank}} U\ge538,\qquad b\le848+\kappa\le859 .
```
The rank calculation uses $t=84$ in the fourth-moment formula. This leaves the upper bound target open.

Run `lake build +Conway99.DistantRank` for the targeted build. The eight statements from `distant_weight` through `distant_upper` in the [audit](../../lean/Conway99/Audit.lean) passed blind statement review. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The joint export of 116 roots passed `leanchecker-paranoid --from-export`.
