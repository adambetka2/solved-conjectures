# Rooted plaquette cumulants

## Statement fixed 26 December 2026

Use the [Wilson excess and Haar measure](surface_weights.md) and [time cuts](time_cuts.md). In a periodic box put $Z(A)=\int\prod_{q\in A}(1+f_q)$ for $A\subseteq W$, where $W$ is the set of all plaquettes. For a root $p\notin X$ define $c_p(X)$ by the triangular identity
```math
\int f_p\prod_{q\in X}(1+f_q)
 =\sum_{Y\subseteq X} c_p(Y) Z(X\setminus Y).
```
The [Lean statements](../lean/SquareGap/Range/ActivityTest.lean) fix the following claims.

1. For all real couplings and $L,T\ge2$, a link contained in just one member of $`X\cup\{p\}`$ gives $c_p(X)=0$. If $`X\cup\{p\}`$ is connected through links incident to precisely two faces of that set, $c_p(X)$ equals the Haar integral of the product of the excesses on that set.
2. For every real coupling and $L,T\ge2$, suppose $X=A\sqcup B$ with $B$ nonempty. If the set of links common to $`A\cup\{p\}`$ and $B$ is a forest, $c_p(X)=0$. The precise condition requires every nonempty subset of those links to have a vertex incident to exactly one of its links.
3. At integer $t\ge3$, $L=2t$, $b\ge0$, take the two boxes and seams $P,Q$ from the time comparison. In each box suppose there are $s\ge1$ and nonnegative numbers $v_p$ on $W$ with $v_p\ge1$ on $Q$ and $v_p\le d$ on $P$. The choices may differ between boxes, with a common $d$. For each $p\in W$ assume
```math
\sum_{X\subseteq W\setminus\{p\}} \max(-c_p(X),0)s^{|X|+1}\le s-1.
```
For each $p\in W\setminus Q$ assume
```math
\sum_{X\subseteq W\setminus\{p\}}|c_p(X)|s^{|X|+1}\sum_{q\in X}v_q\le v_p.
```
If $12L^3 d\le 1/24$, prove that for every time unit $a_t>0$ the full physical gap admits a common positive lower bound for integer spatial sides at least $1920t$.

## Reason to try this

The [link neighborhood estimate](../../surface-gap/PROOF.md) is expensive even for an elementary cube. The proposed argument uses the connected coefficients above, so one cube affects five other plaquettes in the response sum. Only negative coefficients are charged to the denominator. The proof strategy is to expand the insertion mean recursively, to bound the partition ratios after deleting $X$ by $s^{|X|}$ and to telescope their variations one member of $X$ at a time. For a forest of shared links, gauge symmetry should make the conditional integral over one side constant. The remaining open estimate concerns the complete family of supports, including branching and winding configurations.
