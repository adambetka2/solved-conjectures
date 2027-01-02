# Counting periodic surfaces

## Statement fixed 26 December 2026

Use the periodic Wilson plaquette set in the [cumulant problem](plaquette_cumulants.md). The [Lean statements](../lean/SquareGap/Range/CycleTest.lean) set three targets.

1. At a vertex let $E$ be the 24 edges of $K_{2,2,2,2}$ on the eight oriented directions. For $F\subseteq E$ let $\partial F$ be its odd degree vertices. If $\partial F\ne\varnothing$, prove
```math
\sum_{Y\subseteq E\setminus F,\ \partial Y=\partial F}(23/100)^{|Y|}\le1.
```
2. In every periodic $L^3\times T$ with $L,T\ge3$, for each plaquette $p$, sum over all plaquette sets $X$ containing $p$ which have even incidence at every link and no proper nonempty subset with that property. Prove
```math
\sum_X(23/100)^{|X|-1}\le1.
```
3. In the same boxes, sum over all plaquette sets $X$ containing $p$ connected through links of incidence two in $X$ and having no link of incidence one. Prove
```math
\sum_X(1/5)^{|X|-1}\le1.
```

Connectivity by itself allows an exposed link. The preliminary unrestricted count would fail already on the twenty two-plaquette sets through $p$ and was discarded before proving. The [single link cancellation](plaquette_cumulants.md) explains the support restriction in the third statement. No such restriction is needed in the second statement because even incidence implies it.

## Approach

These estimates address the unbounded area sum in the [chain bound](surface_weights.md) without a list of surfaces. For the first statement, expand the parity indicator into characters of eight signs and estimate the effect of deleting one or two edges. For the second, extend a partial surface by resolving all incident faces at one vertex of an odd link. Minimality guarantees a new odd link until completion. For the third, resolve just one link of incidence one in the partial surface. The two counts have different weights because only the second enforces parity.

## Derivation

For a set $A$ of incident pairs and a subset $D$ of the eight directions, define $W_A(D)=\sum_{Y\subseteq A,\ \partial Y=D}q^{|Y|}$, $q=23/100$. Orthogonality of sign characters in [SignSum](../lean/SquareGap/Range/SignSum.lean) gives
```math
W_A(D)=2^{-8}\sum_{\sigma\in\{\pm1\}^8}
 \prod_{u\in D}\sigma_u\prod_{uv\in A}(1+q\sigma_u\sigma_v).
```
Group signs by axis. Each pair of axes gives four integer factors $100+23\sigma_u\sigma_v$. [SignBounds](../lean/SquareGap/Range/SignBounds.lean) identifies this expression for $A=E$ with the integer sum in [SignTable](../lean/SquareGap/Range/SignTable.lean) divided by $256\cdot100^{24}$. The kernel checks the integer bounds directly for all eight membership bits of $D$.

| $`\#D`$ | Lower bound on $1000W_E(D)$ | Upper bound |
|---|---:|---:|
| 0 | 2170 | 2171 |
| 2 | 1333, or 1421 for distinct axes | 1422 |
| 4 | 1078 | 1109 |
| Other | 0 | 894 |

For $e\in A$ with endpoints $\partial e$, multiply by $1-q\sigma_u\sigma_v$ to obtain
```math
(1-q^2)W_{A\setminus\{e\}}(D)=W_A(D)-qW_A(D\triangle\partial e).
```
Take $D=\partial F$. Removing all of $F$ can only decrease each sum. With four odd directions, remove one incident edge, leaving two or four directions in the subtracted term. With two odd directions, remove their joining edge if present. Otherwise remove one incident edge at each. In the twice-subtracted formula the positive correction has coefficient $q^2$. If its parity argument is empty, both singly subtracted terms are on distinct axes, so the bound 1421 applies. These cases prove [local_count](../lean/SquareGap/Range/EdgeDeletion.lean).

[SurfaceCover](../lean/SquareGap/Range/SurfaceCover.lean) proves an induction for families of sets. At a nonempty partial set $A$ that has a strict extension in the family, find a collection of nonempty additions $Y$ disjoint from $A$, covering all extensions, with $\sum_Y q^{|Y|}\le1$. This gives $\sum_{X\supseteq A}q^{|X|-|A|}\le1$ by induction on the maximum remaining size. The proof permits multiple choices for the same extension. For [supported_count](../lean/SquareGap/Range/SurfaceCover.lean), an incidence-one link in $A$ has at most five further incident plaquettes and at least one must occur in every extension.

For [cycle_count](../lean/SquareGap/Range/CycleCount.lean), choose a link odd in $A$. At its initial site, [VertexPairs](../lean/SquareGap/Range/VertexPairs.lean) injects the incident plaquettes into $E$ and identifies the parity at each direction with parity at the corresponding lattice link. The faces of $A$ there give $F$ with $\partial F\ne\varnothing$. The other incident faces of any closed extension give an allowed completion. This proves the covering hypothesis. Both counts start with $`A=\{p\}`$. Every nonempty proper subset of a set connected through incidence-two links has an exposed link. Consequently such a connected set with even incidence is minimal.
