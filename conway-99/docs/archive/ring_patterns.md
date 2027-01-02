# Ring patterns and the square space

## Statement on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every finite simple graph with Mathlib parameters $99,14,1,2$ and no symmetry assumption, let $m$ be the dimension over $\mathbb Q$ of the [square space](square_correspondence.md). Its elements are the symmetric matrices $X$ that vanish on the diagonal and on edges, take opposite values on the two diagonals of every square, and satisfy $AX+XA+X=0$. The theorem [`gap_ceiling`](../../lean/Conway99/RunTotal.lean) is
```math
m\le723 .
```
With the lower bound [`square_lower_nine`](../../lean/Conway99/EdgeNine.lean), [`gap_bounds`](../../lean/Conway99/RunTotal.lean) gives $289\le m\le723$ and $58\le\dim P(c)\le492$ for the primitive space at every vertex. Since $p+298=m+k$ and $k\le9$, the [period space](balanced_periods.md) has dimension $p\le434$ by [`period_ceiling`](../../lean/Conway99/RunTotal.lean). The [previous bound](edge_rank.md) was 741.

**The interval is compatible with existence.** By [the value of](square_value.md) $`m`$ a contradiction from this dimension needs $m\le286$.

| Bound | Theorem | What was added |
| ---: | --- | --- |
| 737 | [`layer_ceiling`](../../lean/Conway99/LayerRank.lean) | exact joint trace and the layer of eigenvalue 3 |
| 736 | [`star_ceiling`](../../lean/Conway99/StarCeiling.lean) | integer bound for vertex stars on squares |
| 735 | [`coincidence_ceiling`](../../lean/Conway99/CoincidenceCeiling.lean) | density of coincidences |
| 732 | [`edge_ceiling`](../../lean/Conway99/EdgeCeiling.lean) | both sides of the edge square |
| 731 | [`cube_ceiling`](../../lean/Conway99/CubeCeiling.lean) | exact cube count in the second moment |
| 730 | [`hub_ceiling`](../../lean/Conway99/HubCeiling.lean) | integer bound for vertex stars on edges |
| 728 | [`run_ceiling`](../../lean/Conway99/RunCeiling.lean) | squares without prisms around a coincidence |
| 727 | [`link_ceiling`](../../lean/Conway99/LinkCeiling.lean) | $M\le5544-4P$ |
| 726 | [`skew_ceiling`](../../lean/Conway99/SkewCeiling.lean) | a third cube needs a skew path |
| 725 | [`cap_ceiling`](../../lean/Conway99/CapCeiling.lean) | a third cube on a flat pair needs a cap at each end |
| 724 | [`fork_ceiling`](../../lean/Conway99/ForkCeiling.lean) | forks, runs of coincidences and their gaps |
| 723 | [`gap_ceiling`](../../lean/Conway99/RunTotal.lean) | the exact star square and runs of prism squares |

## Notation

A walk is a square $`x\,u\,y\,v`$ with a starting corner and a direction. There are 16632 walks, eight for each of the 2079 squares. Let $r$ be the third vertex on $uy$. The step $s$ sends the walk to $`v\,y\,r\,k`$. Repeating it moves around the triangle $uyr$, so the walks at a triangle form closed rings.

- $P$ is the number of unordered triangular prisms.
- A walk is a **coincidence** if $x$ and $v$ are also joined by a square through another triangle at $r$. Let $M$ be the number of such walks.
- A walk is **flat** if its square lies in no prism.
- A walk has a **skew path** if the third vertex on $xv$ is adjacent to the last vertex of the walk $s^2$, and its square lies in one prism whose triangles contain $xu$ and $yv$. Let $\Omega$ be the number of such walks.

## A budget for dense subgraphs

If $n$ distinct vertices have at least $m_i\ge1$ neighbors among themselves, and $t$ further vertices each have at least three neighbors among them, then
```math
\sum_i\big((m_i-1)^2+1\big)+2t\le2n^2-30n+198 .
```
This is [`outer_budget`](../../lean/Conway99/DegreeBudget.lean). It follows from $A^2=12I-A+2J$ and $(d-1)(d-2)\ge0$ for integers $d$. Every excluded configuration below violates it. The configurations were chosen by hand at the worst point of the current estimate, and each exclusion is a deduction in Lean. No enumeration was used.

| Excluded | Vertices | Theorem |
| --- | ---: | --- |
| a coincidence on a prism square with skew paths both ways | 12 | [`own_skew`](../../lean/Conway99/SkewPaths.lean) |
| a coincidence with both own squares in prisms and caps at both ends | 12 or 13 | [`capped_own`](../../lean/Conway99/CappedSpindles.lean) |
| a double coincidence on a prism square with a skew path | 12 | [`double_skew`](../../lean/Conway99/DoubleSkew.lean) |
| a square with a corner at each of its four vertices | 12 | [`four_corners`](../../lean/Conway99/FourCorners.lean) |
| a skew path followed by two prism squares | 12 | [`skew_prisms`](../../lean/Conway99/SkewPrisms.lean) |
| two consecutive prism squares with all four skew paths | 13 and 2 outside | [`full_pair`](../../lean/Conway99/SkewPrisms.lean) |

## Cubes

The second moment of the [two-endpoint operator](diagonal_moves.md) equals a constant plus three times the numbers of prisms and cubes. A pair of opposite corners lies in at most three cubes. Three cubes force either a skew path or a capped coincidence. Hence, with $B$ the number of capped walks, [`moment_capped`](../../lean/Conway99/CapCeiling.lean) gives
```math
\mathop{\mathrm{tr}}Z^2\le228690+3P+\tfrac38\Omega+\tfrac3{16}B .
```

## The star square

Let $\Sigma$ be the projection to the edge weights spanned by vertex stars, orthogonal to triangles. For a square let $\mu$ be the integer vector [`markDefect`](../../lean/Conway99/StarBound.lean). It compares, at each vertex, the triangles joining one diagonal with those joining the other. The value of the square is
```math
\tfrac4{297}\big(868+15\,\mu\cdot\mu-26\,a\cdot\mu+\mu\cdot A\mu\big),
```
where $a$ is the image under $A$ of the signed corners. The earlier estimate dropped the part of eigenvalue 3. [`mark_form`](../../lean/Conway99/StarSharp.lean) keeps it:
```math
15(\mu\cdot\mu+a\cdot\mu)+\mu\cdot A\mu+2e\ge0 ,
```
where $e$ counts the coincidences on the four sides. The proof charges every edge between two marked vertices to a marked vertex away from the square. Such a vertex has 14 neighbors, exactly four next to each diagonal, and a budget of 15. Summing over squares gives [`sharp_star`](../../lean/Conway99/StarTotal.lean):
```math
\|\Sigma APA\|^2\ge7224-\tfrac{82}{99}P-\tfrac1{297}M ,
```
in place of $7126-\tfrac{76}{99}P$.

## Runs

In a ring, consecutive squares in one prism form runs, separated by gaps of flat squares. By the last two exclusions a run of length $\ell$ carries at most $\ell+1$ skew paths, counted in both directions. [`run_total`](../../lean/Conway99/RunTotal.lean) sums this. [`flat_sole`](../../lean/Conway99/RunTotal.lean) and [`flat_wide`](../../lean/Conway99/RunTotal.lean) say that coincidences cannot use the single flat squares between two runs, and need gaps of length at least two.

The [rank test](../../lean/Conway99/EdgeCeiling.lean) with $(f,g,l,p,t,z)=(4,2,161,-13,\tfrac{26}{25},81)$ and these linear inequalities gives $m<723.97$.

## What remains

At the worst point of the inequalities all coincidences are double, there are no skew paths, and every coincidence is capped. The certificate then gives about 723.91. Without coincidences it still gives about 723.6. A bound of 722 therefore needs a gain near one at both points. These two numbers come from a linear program outside Lean.

**The weakest missing fact** concerns the vector $\mu$ of the star square. The estimate allows $\mu=0$ at every vertex away from the square. In the linear program, an average of $\mu\cdot\mu=2$ over such vertices, counted at the full weight 15, would give 722. In G1, G5, G7 and G8 the value of $\mu\cdot\mu+a\cdot\mu$ was at least 34 on every one of 60 random squares. So one would only have to show that the squares of such a graph cannot almost all be free of defects. The condition $\mu=0$ says that every path $`i\,p\,x\,u`$ with $i\not\sim u$ closes up: the two common neighbors of $i$ and $u$ are joined through a second triangle at the third vertex on $px$. Following this rule for eight steps with a script gave 24 vertices and no contradiction with the budget. Next to a prism square with skew paths both ways, two uses of the rule on 14 vertices do contradict it, so such a square should force a defect. Four uses next to a capped coincidence do not. This was computed for the generic case only and is not proved.

Three routes were tried and set aside.

1. Using the cross term between star and thin edge weights twice. A large number of almost prisms at a pair of vertices could cancel the gain.
2. The triangle part of $AXA$ on edges. It is new information, but in G1, the most regular graph on 243 vertices, it improves the test by less than one.
3. A second test on the [dual side](dual_ceiling.md). Its forecast is lower, but the thin part needs traces of longer words that are not controlled.

## Verification

The root library builds, and all theorems named here use only `propext`, `Classical.choice` and `Quot.sound`. The independent kernel check accepts them. A reviewer who had not seen the proofs translated the statements of `gap_ceiling`, `outer_budget`, `full_rank_test`, `met_third`, `sharp_star`, `moment_capped`, `skew_prisms`, `full_pair` and the three run inequalities from Lean and found them to match.

```sh
lake build Conway99
lake env leanexport Conway99.RunTotal -- \
  Conway99.Correspondence.gap_ceiling \
  Conway99.Correspondence.gap_bounds \
  Conway99.Correspondence.period_ceiling > /tmp/ring_patterns.export
lake env leanchecker-paranoid --from-export /tmp/ring_patterns.export
```

No search of prior work was made for these bounds, so priority is unchecked.
