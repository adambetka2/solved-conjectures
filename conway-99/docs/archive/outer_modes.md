# Eigenspaces outside a triangle

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For any triangle $T$ of a graph with Mathlib parameters $99,14,1,2$ let $U$ be the 36 neighbors outside $T$, and $O$ the 60 vertices in neither $T$ nor $U$. The rational eigenspaces of $A$ for $3,-4$ are $E,F$ of dimensions 54 and 44. Let $E_O,F_O$ be the subspaces supported in $O$.

The target here is
```math
 E\longrightarrow\mathbb Q^U\text{ is onto},\qquad \dim E_O=18,\qquad
 \dim F_O=8+\dim H_U ,
```
where $H_U$ consists of functions on $U$ constant on adjacent pairs and with total sum zero. If the induced cubic graph has $t$ components then $\dim H_U=t-1$. [Zhang's projection](https://github.com/mxym/math/blob/bf79c228b571440c34d05adfe23fbc7bda78f33e/research/conway-99/progress/2026-12-29-226-triangle60/README.md) already gives the negative dimension $7+t$ over the reals and a projection diagonal. We use both signs to study square weights and their restriction to the 36 neighbors. Compare the [one-vertex calculation](column_recovery.md) on 84 sites.

The aim is $301\le m\le400$ for the [rational square space](square_correspondence.md). A matrix vanishing on the columns indexed by $U$ must vanish on the columns at $T$ as well, by the square rule on diagonals from $T$ to $O$. Its mixed block then pairs $F_O$ with $E_O$. To use that fact for a numerical bound one must also control the rank of the columns on $U$.

## The two dimensions

[OuterModes](../../lean/Conway99/OuterModes.lean) gives `outer_mode_ranks`. Let $B=A_{UU}$. By `fringe_cubic` the induced graph on $U$ is cubic. Restricting the two orthogonal projectors to principal blocks gives
```math
 7(P_E)_{UU}=4I+B-\tfrac{2}{11}J,\qquad
 7(P_F)_{UU}=3I-B+\tfrac19J .
```
Each block has the rank of the corresponding coordinate restriction by `sites_gram_rank`. Summing the equations shows that a kernel vector has sum zero in either case. On such vectors $B$ has no eigenvalue $-4$, and its $3$-eigenvectors are precisely those constant on each component, by sums of squares on the edges. This proves `fringe_positive_kernel` and `fringe_negative_kernel`. On $T$ an eigenvector vanishing on $U$ satisfies the eigenvector equation for the complete graph on three points, with eigenvalue $3$ or $-4$. Both force zero by `pole_zero`. Subtract the ranks from 54 and 44.

The fourteen statements through `outer_mode_ranks` compiled with `lake build +Conway99.OuterModes`. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay using `leanchecker-paranoid --from-export` succeeded. A separate reader checked the definitions and the statement against Conway’s question without seeing the proof.

## A target for the invisible columns

Write $M_O$ for the square weights in $M$ supported on $O\times O$. Test
```math
 2\dim M_O\le15(8+\dim H_U).
```
The method is to project each column onto $F_O$, then compare with the orthogonal projection onto opposite square signs. A single column can use at most one entry per square. Its squared norm after the sign projection is at most a quarter of its starting squared norm.

## Bounds checked on the square space

[OuterTrace](../../lean/Conway99/OuterTrace.lean) gives a general statement. For $S\subseteq V$ let $M_S$ consist of square weights vanishing on rows outside $S$, so also on those columns by symmetry. Let $F_S$ be the part of $F$ supported in $S$. Suppose each vertex lies on at most $n$ squares wholly in $S$. Each such square gives a unique opposite vertex because two nonadjacent points have precisely two common neighbors. Then `site_trace_bound` gives
```math
 2\dim M_S\le n\dim F_S .
```

Indeed $Y\in M_S$ satisfies $P_FY+(P_FY)^t=Y$ by `mixed_row_split`, so $P_FY$ is supported in $S\times S$ and is also $P_{F_S}Y$. The orthogonal projection $Q$ to $M_S$ satisfies $Q(P_FY)=Y/2$. Taking traces via matrix units gives
```math
 \frac{\dim M_S}{2}=\sum_{i,j}\|Q(P_Fe_i e_j^t)\|^2
```
for the entrywise norm, by `mixed_row_trace`. In each summand replace $P_Fe_i$ by $P_{F_S}e_i$ and then set its entries to zero except at the opposites of $j$ in squares wholly in $S$. These replacements leave the pairing with every $Y\in M_S$ unchanged. Projection onto opposite square signs leaves exactly a quarter of the squared norm since each surviving entry contributes to a distinct square. Further projection to $M_S$ can only reduce it. Sum first on $j$, using the hypothesis on $n$, then on $i$, using the trace of $P_{F_S}$.

For $S=O$, the [outer face bound](outer_surfaces.md) gives at most sixteen incident faces. Each vertex sees eight outer and six other neighbors. Its local matching therefore gives at least one all-outer triangle, leaving at most fifteen squares. Write $c=\dim H_U$. By `outer_trace_bound`,
```math
 2\dim M_O\le15(8+c).
```
A cubic induced graph with at most one common neighbor on each edge has an edge at each vertex whose two neighborhoods are disjoint. Otherwise the three neighbors there would have degree one in their induced graph. Thus each component contains at least six vertices. In Lean this yields $c\le5$ by projection onto $H_U$. The projection diagonal plus $1/36$ is at most $1/6$ by the six equal coordinates of the projected vector after restoring the constants. The result is $\dim M_O\le97$ in all cases and $\dim M_O\le60$ if $c=0$.

## What the 36 columns leave

Let $r$ be the rank of reading all columns indexed by $U$ on $M$. By `fringe_kernel` in [OuterColumns](../../lean/Conway99/OuterColumns.lean), its kernel is $M_O$. Indeed the entries between $T$ and $O$ have opposite pairs inside $U$, and the entries within $T$ vanish. Hence `fringe_rank_exact` and `fringe_rank_bound` give
```math
 m=r+\dim M_O,\qquad 192\le r,\qquad 2m\le 2r+15(8+c).
```
The theorem `fringe_square_targets` gives both desired bounds **if** at one triangle
```math
 301\le r,\qquad 2r+15c\le680 .
```
Neither of these hypotheses on the rank is established here. When $c=0$ this requests $301\le r\le340$. A triangle rotation supported on three outer vertices as a skew matrix need not remain supported there after taking the commutator with $A$.

The 27 checked statements from the last two modules compiled with `lake build +Conway99.OuterColumns`. The axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay using `leanchecker-paranoid --from-export` succeeded. A separate reader checked the nine principal statements and quantifiers without seeing the proofs.

## A local Gram test

The remaining target in this note is to replace 97 by 45 for all triangles. An invisible weight $Y$ has $CY=0$, where $C=A_{UO}$. Thus $Y$ belongs to the kernel studied in the [Strong Arnold property](https://arxiv.org/pdf/1512.04972#page=11) for $C^t C$ on the graph of pairs having a common neighbor in $U$. Its nonzero entries can occur only where $C^t C$ is zero, since two opposite points of an outer square already have both common neighbors outside the fringe. We will not assume that property.

Consider a row of $Y$. It is supported on at most fifteen sites. On the outer points, $C^t C-J$ has diagonal five and all other entries have magnitude at most one. Every column of $Y$ has sum zero, so the centered matrix still annihilates it. A Cauchy inequality should bound the fraction of row energy at a site by $14/39$. Apply the [overlap bound](outer_surfaces.md) to the projections onto these row spaces.

## The 45-dimensional bound

In [OuterGram](../../lean/Conway99/OuterGram.lean), `fringe_gram_zero` gives $(C^t C-J)Y_{OO}=0$. The zero on the right follows from $AY+YA+Y=0$ on $U\times O$ and zero row sums. For an entry $Y_{xy}\ne0$ in a column this yields
```math
 25Y_{xy}^2\le14\sum_{z\ne x}Y_{zy}^2 .
```
By symmetry `outer_coordinate_bound` gives $39Y_{xy}^2\le14\sum_z Y_{xz}^2$ for every entry.

Choose any one corner of each face and sum that row over the face. The result is zero for a triangle. It is the entry on the chosen diagonal for a square. Thus `outer_sign_injective` embeds $M_O$ in face coordinates. The absolute value of a square coordinate agrees with the absolute value of the opposite entry at any of its four corners. At $x$ restrict this embedding to the coordinates incident to $x$, obtaining a space $L_x$ of local readings. Its projection diagonals $c$ are at most $14/39$ by `local_sign_mass`. At most sixteen can be nonzero, so their sum, the dimension of $L_x$, is at most five by integrality.

A square contributes $c/(4(2-c))\le39c/256$ at each corner to the [overlap bound](outer_surfaces.md#eight-labels). Triangles contribute zero. Therefore
```math
 \dim M_O\le60\cdot 5\cdot39/256<46.
```
This is `outer_gram_bound`. The consequences `fringe_rank_interval` and `fringe_beyond_rotations` hold for every triangle and every graph with the prescribed parameters:
```math
 244\le r\le m\le r+45,\qquad
 r\ge13+\mathop{\mathrm{rank}}(\text{reading } U\text{ on triangle rotations}).
```
The theorem `fringe_rank_targets` gives $301\le m\le400$ if $301\le r\le355$ at one triangle. The unconditional bound on $m$ alone is unchanged.

## Finite-field comparisons

The [calculation](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/outer_columns.py) uses the first triangle in each of the [eight specified graphs](observation_budget.md#test-on-eight-graphs) with 243 vertices. Here $|U|=60$ and $|O|=180$. The counts are dimensions over the two fields of orders 1000003 and 65539, which agreed. Each sequence gives the initial dimension, the kernel after reading the three columns of $T$, and the kernel after also reading $U\times U$. After additionally reading all columns indexed by $U$, every kernel was zero. In the rotation column all dimensions count matrices. Relations among the coefficients of triangle rotations have been removed.

| Graph | Mixed square weights | Rotations | Relations among rotation coefficients |
| --- | ---: | ---: | ---: |
| G1 | 2640, 2043, 1144 | 880, 435, 300 | 11 |
| G2 | 1534, 981, 440 | 890, 445, 310 | 1 |
| G3 | 1580, 991, 323 | 890, 363, 300 | 1 |
| G4 | 1769, 1173, 422 | 889, 390, 300 | 2 |
| G5 | 1536, 939, 306 | 890, 379, 306 | 1 |
| G6 | 1304, 709, 307 | 891, 354, 306 | 0 |
| G7 | 1250, 653, 312 | 891, 354, 312 | 0 |
| G8 | 1327, 730, 310 | 891, 356, 310 | 0 |

For example, the intermediate reading leaves a single dimension modulo rotations in G6 and 844 in G1. The fact that all full readings were injective gives a reason to study $M_O$ further. Injectivity would identify the two dimensions $m$ and $r$ without giving a numerical bound for either.

```sh
cd conway-99/experiments
for q in 1000003 65539; do
  uv run --no-project --with python-flint --with numpy --with scipy python -B outer_columns.py --full --prime "$q" 1 2 3 4 5 6 7 8
done
```

## Verification of the Gram test

`lake build +Conway99.OuterGram` compiled the module. All 23 checked statements used only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay using `leanchecker-paranoid --from-export` succeeded. A separate reader checked the six main statements against the definitions and source without seeing the proofs. In particular both rank hypotheses in `fringe_rank_targets` apply to the same triangle.
