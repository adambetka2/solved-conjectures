# Two cuts in time

## Statements fixed 26 December 2026

Use the [Wilson operator](wilson_range.md) and [thermal ratio](thermal_ratio.md). At integer $t\ge3$ let $L=2t$ and compare the two periodic lattices $L^3\times t$ and $L^3\times 2t$. Within a single lattice take $W$ to be all plaquettes. Write $F(A)$ for the logarithm of the [normalized partition function](../../surface-gap/lean/SurfaceGap.lean) using just the plaquettes of $A$ at a fixed coupling $b$. Set
```math
D(P,Q)= F(W)+F(W\setminus (P\cup Q))-F(W\setminus P)-F(W\setminus Q).
```
Take $P$ to consist of temporal plaquettes ending at time $0$ and $Q$ those ending at time $\lfloor t/2\rfloor$. On the larger lattice lift both sets by repeating them with period $t$. Write $D_t$ and $D_{2t}$ for these two variations.

1. For all real $b$, prove $f(t)=2D_t-D_{2t}$ for the thermal ratio of the original Wilson partition functions.
2. Suppose $W\setminus P\subseteq A\subseteq W$ and $p\in P\setminus A$. If, in both boxes, the change in $F$ from inserting $p$ differs by at most $d$ between $A$ and $A\setminus Q$ for all such $A,p$, prove $|f(t)|\le12L^3 d$.
3. For $b\ge0$, suppose the full [Gas.Sparse](../../surface-gap/lean/SurfaceGap.lean) predicate holds at this $b$ for both boxes. This requires common $0\le \varepsilon<1$ and $a>1$ and both sum bounds for every plaquette in each box. Suppose also that
```math
24L^3(1-\varepsilon)^{-1}a^{-\lfloor t/2\rfloor} \le 1/24.
```
Prove that for each time unit $a_t>0$ the physical transfer gap is bounded below by a common $m>0$ on all integer spatial sides at least $1920t$.

The [Lean statements](../lean/SquareGap/Range/SeamTest.lean) are FoldIdentity, SeamEstimate and SparseGap. The open question is how to obtain the requisite insensitivity of the insertion cost in the [target interval](wilson_range.md). This comparison would remove the trace insertion sum, interpolation in the coupling and the quantification over all periodic boxes in the [surface argument](../../surface-gap/PROOF.md). The proposed proof cuts the double cover at the missing temporal plaquettes. After the cut it has two independent copies of the smaller system. A telescoping sum then compares the costs of restoring individual plaquettes.

## Checked results

[TimeCover](../lean/SquareGap/Range/TimeCover.lean) proves that a cut can be placed at any time using the bijection with two copies of the smaller set of links. For a seam ending at time $r$ the copies exchange at the wrap around and are cut between $r-1$ and $r$. Product Haar measure is preserved. The scalar normalizations of the full partition functions cancel because the larger lattice has twice as many plaquettes. Substituting these identities gives [fold_identity](../lean/SquareGap/Range/SeamIdentity.lean). Telescoping the insertion costs and counting $3L^3$ plaquettes on the first seam and $6L^3$ on its lift gives [seam_estimate](../lean/SquareGap/Range/SeamIdentity.lean).

To use the surface expansion, put $k=\lfloor t/2\rfloor$. On a plaquette with starting time $i$ reduced modulo $t$, use $h=\min(k,|i+1-k|)$. Its values at $P$ and $Q$ are $k$ and $0$ respectively, and plaquettes sharing a link differ by at most one. The two sparse estimates in the existing surface argument bound the normalized insertion mean by $\varepsilon$ and its variation by $2a^{-k}$. Taking the logarithm costs at most $(1-\varepsilon)^{-1}$. The resulting [sparse_gap](../lean/SquareGap/Range/SeamDistance.lean) is conditional on both sparse estimates and the numerical inequality.

The namespace is `Results.YMSquareBound.Range.Cut`. All three statements compiled with propext, Classical.choice and Quot.sound. An independent statement audit checked the quantifiers and pointed out the need to spell out the side conditions of the sparse predicate above.
