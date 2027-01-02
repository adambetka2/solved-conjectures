# Entropy and cutoff on graph covers

**Status.** The proposed [cover criterion](lean/CoverEntropy/Statement.lean) is proved in both directions. It is a partial result toward [Peres's conjecture](https://arxiv.org/pdf/2307.10066#page=6), which remains open here.

## Theorem

[CoverEntropy.cover_criterion](lean/CoverEntropy/Criterion.lean) proves `CoverCriterion`. Fix an integer $d\ge3$. For each $n$ take a surjective graph cover $G_n\to H_n$ of finite connected simple $d$-regular graphs. The projection is bijective on each neighbor set. Assume $G_n$ is vertex-transitive, $N_n=|G_n|\to\infty$ and a single $\gamma>0$ bounds the simple-walk spectral gaps of all $G_n$ from below. There is no assumed bound on the number of sheets or transitivity assumption on $H_n$.

Use rate-one continuous time with kernel $\exp(t(P-I))$. Write $t_X(\varepsilon)$ for the infimum of nonnegative times when every starting vertex is within $\varepsilon$ of uniform in total variation. Fix a real sequence $s_n$. Assume one of the following.

1. Eventually $s_n>0$ and $t_{H_n}(\varepsilon)/s_n\to1$ for every fixed $0<\varepsilon<1$.
2. $s$ is identically zero and $t_{H_n}(\varepsilon)/\log N_n\to0$ for every such $\varepsilon$.

Put $v=(d-2)/d$ and
```math
T_n=\max\left\{\frac{\log N_n}{v\log(d-1)},s_n\right\},\qquad r_n=\lceil vT_n\rceil .
```

Write $B_r(x,y)$ for the endpoint probability of a nonbacktracking walk from $x$ after $r$ steps. At step one choose uniformly among all neighbors, then uniformly among neighbors other than the previous vertex. At length zero stay at $x$. For each row $p=B_r(x,\cdot)$, let $\bar p(y)$ be the average of $p$ on the fibre through $y$. Set $D_r=N_n^{-1}\sum_x \mathrm{KL}(p\Vert\bar p)$ with the row chosen before averaging. Then
```math
\left[\forall \varepsilon\in(0,1),\quad t_{G_n}(\varepsilon)/T_n\longrightarrow1\right]
\quad\Longleftrightarrow\quad
D_{r_n}/\log N_n\longrightarrow0 .
```

[CoverEntropy.deficit_of_cutoff](lean/CoverEntropy/Criterion.lean) needs no base mixing assumption. [CoverEntropy.cutoff_of_deficit](lean/CoverEntropy/CoverLower.lean) uses it. [CoverEntropy.AtScale.ratios](lean/CoverEntropy/CoverCutoff.lean) gives $t_{G_n}(\varepsilon')/t_{G_n}(\varepsilon)\to1$ from the left side.

## Proof

* **One length controls later lengths.** [The path coupling](lean/CoverEntropy/WalkCoupling.lean) connects lengths $r$ and $r+s$. Relative to restarting from the endpoint, forbidding the previous edge costs a likelihood factor at most $d/(d-1)$, regardless of $s$. [Projection and uniform lifting](lean/CoverEntropy/CoverWalk.lean) give $D_{r+s}\le D_r+\log(d/(d-1))$. The argument allows zero entries.
* **Pass to continuous time.** [CoverEntropy.heat_transfer](lean/CoverEntropy/HeatTransfer.lean) bounds the analogous heat deficit for $t>0$ and $0<a\le1$ by
  ```math
  D_r+\log\frac{d}{d-1}+(\log N_n)a^{-r}\exp\left(t\left(\frac{(d-1)a+a^{-1}}d-1\right)\right).
  ```
  At $t=(1+\eta)T_n$ the last term is $o(\log N_n)$ for a suitable $a<1$. [Comparison with the base](lean/CoverEntropy/BaseHeat.lean) and [the surprisal bound](lean/CoverEntropy/WorstStart.lean) use transitivity and the gap to obtain [the upper bound at every fixed accuracy](lean/CoverEntropy/CoverUpper.lean).
* **Lower bound.** [Projecting the heat law](lean/CoverEntropy/BaseLower.lean) bounds the base mixing time by the upstairs time. [The tree ball estimate](lean/CoverEntropy/TreeBall.lean) and [radial tail estimate](lean/CoverEntropy/TreeLower.lean) give the other term in the maximum. This counts reachable endpoints with collisions allowed.
* **Converse.** [The gap bounds the scale](lean/CoverEntropy/LogWindow.lean) by $O(\log N_n)$ under the left side. For one starting point and $p=B_r(x,\cdot)$, take $w=\sum_{s=0}^m p B_s$. Clip $\log(N_n w)$ to $[0,\log N_n]$, assigning zero at zero. Its uniform mean is at most $m+1$. [The path bound](lean/CoverEntropy/BandScore.lean) shows that its expectation under every $B_{r+s}(x,\cdot)$ for $0\le s\le m$ is at least the starting fibre deficit minus $\log d+m\log(d-1)$. [Band transfer](lean/CoverEntropy/BandTransfer.lean) moves the estimate to the heat law. With $r=r_n$, $m=\lceil\eta T_n\rceil$ and $t=(1+\eta)T_n$, [the two radial tails](lean/CoverEntropy/BandLimit.lean) have vanishing cost. First choose $\eta$ and the TV tolerance small, then take $n$ large.

[CoverEntropy.collision_bound](lean/CoverEntropy/Collision.lean) proves $`D_r\le2\log(1+\|B_r-\bar B_r\|_F)`$ for arbitrary stochastic matrices and fibre partitions. Thus [CoverEntropy.collision_cutoff](lean/CoverEntropy/CoverCutoff.lean) gives the same location whenever $`\log(1+\|B_{r_n}-\bar B_{r_n}\|_F)=o(\log N_n)`$ under the cover hypotheses.

## Scope and sources

The [general Lean statement](../vertex-transitive-expander-cutoff/lean/ExpanderCutoff/Statement.lean) quantifies over arbitrary growing sequences with bounded degree. The transition now divides by the degree in $\mathbb R$. Previously Lean evaluated the quotient in $\mathbb N$, which gave zero for every degree above one. The independent statement review checked both this correction and the criterion against [the proposal](../../../frameworks/methods/docs/proof_connections.md). A positive entry has a positive fibre average. An identity cover has zero deficit, but in this case assuming the base mixes at its scale already assumes the corresponding mixing statement. For general transitive expanders the missing implication is to obtain a useful base with the required mixing and a small deficit, or to prove cutoff by another argument. Failure of the test excludes only this location.

See [Salez, Conjecture 1](https://arxiv.org/pdf/2307.10066#page=6), [Problem 2.3](https://arxiv.org/pdf/2508.21055v1#page=26) and the [local literature review](../vertex-transitive-expander-cutoff/docs/transitive_cutoff.md). The approach draws on [Cinna Davis's cover comparison](https://github.com/1337isnot1337/solved-conjectures/blob/15456dc27db7e2343a03c97b135cf296998f5cb8/results/transitive-expander-cutoff/radial-profiles.md), [Wentao Li's path counts](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/main/problems/485/notes/working-note.md) and [entropy notes](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/expander-cutoff/paper.md). The [Hermite form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Ramanujan/GramIntersectionMatrix/HermiteSchurForm.lean) motivated the spectral comparison in the proposal. No automorphic result is used. Priority is unassessed.

## Verification

Run from the repository root with its pinned Lean toolchain.

```sh
lake build CoverEntropy
lake env lean --stdin <<'LEAN'
import CoverEntropy
#print CoverEntropy.CoverCriterion
#print ExpanderCutoff.Peres
#print axioms CoverEntropy.cover_criterion
#print axioms CoverEntropy.collision_cutoff
#print axioms CoverEntropy.AtScale.ratios
LEAN
```

The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
