# The upper endpoint

Fix any finite simple graph with Mathlib parameters $99,14,1,2$ as in [the problem statement](../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. Write $m=\dim_{\mathbb Q}(\texttt{squareSpace}\ G)$, take the counts $C,K,D,P$ from [the mixed test](mixed_test.md#conditions-at-716), and write $U$ for the number of uncovered squares. Let $Q$ count the eight-element sets inducing a cube.

[EndpointRigidity.lean](../lean/Conway99/EndpointRigidity.lean) gives these statements in `Conway99.Correspondence`.

| Lean theorem | Statement |
| --- | --- |
| `cube_spacing_bound` | $Q\le2702$ |
| `upper_prisms` | $m\ge715\implies P\le810$ |
| `endpoint_prisms`, `endpoint_exclusion` | $m=716\implies P\le450$, equivalently $P\ge451\implies m\le715$ using the [upper bound](../lean/Conway99/TipCeiling.lean) |
| `endpoint_spacing` | $m=716\implies 2304\le Q\le2691$ |

The two claims $m=716$ and $P=451$ cannot hold together. Establishing $m=716$ in every such graph remains open here. The earlier [scalar projection](prism_profile.md) still gives the exact range of its stated inequalities.

## Counting cubes

For a rooted cube $(x,b,T)$ in [`cubeSets`](../lean/Conway99/CubeTriples.lean), take the part $`S=\{b\}\cup T`$. Each of its three-subsets has a unique common neighbor. Choosing any of the four vertices of $S$ as $b$ therefore gives a unique root. These four roots form the other part. Exchanging the parts is a fixed-point-free involution by `cube_dual`. The two parts are determined up to exchange by their union.

The equivalence `cube_support_iff` identifies the vertex sets precisely. Each consists of two disjoint independent four-sets linked by every edge except a perfect matching. This is the three-dimensional cube. Each set has two parts, four choices of the distinguished vertex in each part and two orientations in the ordered sum. Hence `cube_mass_supports` gives $K=16Q$. [Zhang's global bound of 2908](https://github.com/mxym/math/commit/3a1d96cb0beddf4b1028fb7b8f17da48f62b10b5) also counts induced cubes. The comparison uses the whole-graph bound, and does not address the separate bound at a fixed vertex.

## Spacing

Write $B$ for [`doubleCount`](../lean/Conway99/FlatSquares.lean), the number of ordered diagonals with two prism directions. Let $S$ be the sum of [`skewValue`](../lean/Conway99/SkewCount.lean) and let $H$ count the walks for which both orientations contribute. Summing [`own_arrows`](../lean/Conway99/RunCount.lean) gives $2S\le12P-2B+H$. In a window of three consecutive walks under [`step`](../lean/Conway99/CoincidenceWalks.lean), at most one contributes to $H$. Adjacent contributions violate [`ahead_full`](../lean/Conway99/RunRules.lean) and contributions two steps apart violate [`skew_half`](../lean/Conway99/SkewPaths.lean). A prism walk contributes nothing throughout its window. Thus $3H\le16632-12P$. The [cap estimate](../lean/Conway99/TipCeiling.lean) gives $K\le33264+2S+C$, so `separated_cubes` gives the second of
```math
K+12P+2C\le49896,\qquad K+2B\le38808+8P+C.
```
Twice the first plus three times the second gives $80Q+C+6B\le216216$. This proves the unconditional bound. The separate `cube_support_budget` retains $g$ induced grids and gives $16Q+C+48g\le44352$.

## Prism bounds

Reversing a meeting and interchanging the two choices of intermediate edge give $4\mid C$ by `meetings_four`. At $m=716$, [`joint_endpoint`](../lean/Conway99/JointCeiling.lean) gives $P\le451$. At 451 the unused part of the first budget is congruent to four modulo eight. The [weighted estimate](../lean/Conway99/TipCeiling.lean) at $(a,b,y)=(1477/10000,1293/50000,12941/500000)$ requires it to be less than four.

For a circuit $xuyv$, let $z,t$ complete the edges $xv,uy$ to triangles. If [`faceCount`](../lean/Conway99/MixedForm.lean) at $xvz,t$ equals three, the next walk has an uncovered diagonal and the present walk cannot be a meeting. This gives
```math
\texttt{faceCount}(x,v,z,t)+\texttt{met}(w)+\texttt{walkPrism}(w)
\le2+\texttt{flat}(\texttt{step}(w)).
```
The sum `hex_uncovered` bounds the ordered sum of squared face counts by $99792-36P+24U-3C$. Substitution in the mixed test adds
```math
\frac{16aby^2}{3}(24948-18P-24U+3C)
```
to the left side in `uncovered_ceiling`. Use [`square_trade`](../lean/Conway99/DoubleDirections.lean), $9P+U\le7676$, and the parity correction at 811 to get `upper_prisms`.

The module builds with `lake build +Conway99.EndpointRigidity`. All 20 public theorem axiom checks returned only `propext`, `Classical.choice` and `Quot.sound`. An independent reader checked the compiled statements against the definitions.
