# Sign symmetry and the response tail

## Statement fixed 26 December 2026

Use the [Wilson excess](surface_weights.md) $f_b$, $Z(b)$ for the single-link partition function, the [rooted cumulant](plaquette_cumulants.md) $c_p$, and the [support conditions](cycle_count.md). Put $g_b=(f_b+f_{-b})/2$ and $v_b=(Z(2b)+1)/(2Z(b)^2)-1$. The [Lean statements](../lean/SquareGap/Range/ParityTest.lean) prescribe three estimates.

* In any periodic $L^3\times T$ with $L,T\ge2$ and any real $b$, let $X$ be a set of valid plaquettes such that no nonempty subset of $X$ has all link incidences even. Then $w_b(X)=\int\prod_{p\in X}g_b(U_p)$.
* In the same boxes, for any real $b$, if $X$ has at least two valid plaquettes, is connected through links incident to exactly two of its plaquettes, and has some link of odd incidence, then $w_b(X)^2\le v_b^{|X|}$.
* For every $L,T\ge3$, $0\le b\le9/10$ and every valid plaquette $p$, sum over all $X$ containing $p$, connected through links of incidence two in $X$, with no link of incidence one, of area at least 256. Prove
```math
\sum_X (|X|-1)(101/100)^{|X|}\,|c_p(X\setminus\{p\})|\le 1/100.
```

## Approach

Expand each excess into even and odd parts. A central sign change at a link reverses terms with an odd number of odd factors on it. In a connected support every nonempty proper subset has an exposed link. Such subsets can be integrated by successive single-link integrations. Apply Cauchy–Schwarz across a bipartition to use the second moment $v_b$ of $g_b$. Combine with the two counting estimates. The last estimate is one part of the second response sum in the cumulant criterion. It leaves out small supports and supports with several components under incidence-two connectivity.

## Derivation

[CenterSigns](../lean/SquareGap/Range/CenterSigns.lean) expands the integrand as a sum over the subsets carrying the odd factor $(f_b-f_{-b})/2$. Negate a single link by the central element $-1$. Haar measure is unchanged and the term changes by a factor $-1$ if the chosen subset has odd incidence there. Thus only closed subsets contribute.

For a connected $X$ with some odd incidence, no nonempty subset can be closed. Split the product of the $g_b$ into a singleton and its complement. In either proper subset, integrate a link belonging to only one remaining face. The squared factor on that face integrates to $v_b$ independently of the other links, since the two opposite densities have constant product $Z(b)^{-2}$. Repeating, then applying Cauchy–Schwarz, proves [odd_bound](../lean/SquareGap/Range/EvenMoment.lean).

[SmallCoupling](../lean/SquareGap/Range/SmallCoupling.lean) uses the logarithmic derivative bounds from [MeanBounds](../lean/SquareGap/Range/MeanBounds.lean) to obtain
```math
1+b^2/8\le Z(b)\le\exp(b^2/8),\qquad b\ge0.
```
For $b\le9/10$, convexity and $\exp(81/200)\le151/100$ give $Z(2b)\le1+63 b^2/100$. The full kernel has second moment at most $1/4$, $v_b\le(19/100)^2$ and $0\le m_b\le109/500$.

For $n\ge256$ the two upper bounds on absolute weights are $k a^{n-2}$, with $(k,a)=(1/4,109/500)$ for closed supports and $((19/100)^2,19/100)$ for all others. [ResponseTail](../lean/SquareGap/Range/ResponseTail.lean) proves
```math
n(101/100)^n k a^{n-2}\le q^{n-1}/200
```
at $n=256$ and then by induction, using $257(101/100)a\le256q$, for $q=23/100$ and $1/5$ respectively. On the specified supports the cumulant equals the weight. Apply the two counts separately to get [response_tail](../lean/SquareGap/Range/ResponseTail.lean).

The number 256 is a starting point for the proved uniform estimate. No enumeration of smaller supports is assumed.
