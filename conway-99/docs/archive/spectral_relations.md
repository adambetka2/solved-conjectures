# Spectral relations

## Target, locked 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. Put $n=\dim\mathrm{negativeTests}$, $t=\dim\mathrm{matchingSpace}$, $k=\dim\mathrm{edgeKernel}$, $m=\dim\mathrm{squareSpace}$ and $p=\dim\mathrm{periodSpace}$ over $\mathbb Q$. The request was to prove, for every graph with Mathlib parameters $99,14,1,2$,
```math
n+t\ge52+k,\qquad\text{equivalently}\qquad m\ge350 .
```
**It was not proved.** `SpectralRelations` in [SpectralRelations](../../lean/Conway99/SpectralRelations.lean) is a definition of the target. The names `spectral_relations` and `spectral_square_lower` are not used for any theorem. The work gives $k\le9$ and hence $m\ge289$, in place of 10 and 288 from [the edge gap](edge_gap.md). A bound of 298 needs $k=0$, or at least $p\ge k$. A bound of 330 needs $p\ge32+k$. Both are open.

The same target is stated with tensors, tilts of a plane and closed polygons in [tensor geometry](tensor_geometry.md).

**This lineage is closed.** Its lower bounds stop near 298 because of the method, not the graph. See [the closing note](boolean_certificates.md#the-trace-lineage-is-closed) and the replacement method there.

## Proved in Lean

The rook graph statement concerns that one graph. All the others assume `G.IsSRGWith 99 14 1 2` and the further hypotheses shown.

| Statement | Content |
| --- | --- |
| `spectral_square_exact` | $m+k=298+n+t$ |
| `spectral_kernel_rank` | $\dim\ker\Phi=n+t+1$ for $\Phi(X,Y)=PX-PY$ on $`\mathrm{farMode}\,3\times\mathrm{negativeBlock}`$ |
| `spectral_excess_iff` | $298+c\le m$ if and only if $c+k\le n+t$ |
| `spectral_equivalents` | Equivalence of $52+k\le n+t$, $350\le m$, $\dim\mathrm{modeImage}\le1729$, $53+k\le\dim\ker\Phi$ and $52+k\le p$ |
| `grids_spectral_relations` | If there are at least $53+k$ grids then $52+k\le n+t$. |
| `spectral_relations_grids` | If $p\le g$ and $52+k\le n+t$ then $52+k\le g$, where $g$ is the number of grids. |
| `joint_targets_grids` | `SpectralRelations` and [`PeriodsFromGrids`](period_grids.md) together give at least 52 grids in every such graph with trivial automorphism group. |
| [`rook_periods`](../../lean/Conway99/RookPeriods.lean) | The $3\times3$ rook graph, with parameters $(9,4,1,2)$, has $p=0$. |

The third line with $c=102$ covers the later target of 400.

### Weights in the edge kernel spread out

Let $X$ be in the edge kernel and $d_x=\sum_yX_{xy}^2$. The statements in [KernelLoad](../../lean/Conway99/KernelLoad.lean) are

| Statement | Content |
| --- | --- |
| `kernel_load` | $11d_x\le\sum_{y\sim x}d_y$ at every vertex |
| `kernel_spread` | $60d_x\le\sum_yd_y$ at every vertex |
| `kernel_support` | If $X\ne0$ then at least 60 rows of $X$ are nonzero. |

Write $R_x$ for the sum of $X_{ab}^2$ over the triangles $xab$, and $\Delta_x$ for the sum over the squares at $x$ of the squared sum of two opposite sides. Either pair of opposite sides gives the same value, since the four sides sum to zero. The exact identity, on paper, is
```math
(A-11I)d=2R+2\Delta .
```
To see it, sum over $y$ the quantity
```math
\sum_{u\sim x,y}(X_{xu}^2+X_{yu}^2)-2(XA)_{xy}^2-2(X^2)_{xy},
```
which on a nonedge is twice the squared sum of two opposite sides. The row sums of $X$ vanish and $A^2=12I-A+2J$. The second statement follows from $(A+12I)(11I-A)=120I-2J$ because $A+12I$ has nonnegative entries. These bounds say nothing if the edge kernel is zero.

### At most nine dimensions

The statements in [WedgeRelations](../../lean/Conway99/WedgeRelations.lean) and [EdgeNine](../../lean/Conway99/EdgeNine.lean) are

| Statement | Content |
| --- | --- |
| `edge_nine` | $k\le9$ |
| `square_lower_nine` | $m\ge289$ |
| `relation_energy` | $\sum_eD_ew_e^2\le2\sum_ew_e^2$ for every weight $w$ in the edge kernel, with $D_e$ below |
| `relation_total` | An exact formula for $\sum_eD_e$ in the two closed walk counts of [the edge gap](edge_gap.md) |
| `light_edge` | A nonzero $w$ in the edge kernel has an edge with $w_e\ne0$ and $D_e\le2$. |

The new input is a relation among three edges. Let $oaa'$ and $obb'$ be triangles at $o$. Let $s$ be the other common neighbour of $a,b$ and $s'$ that of $a',b'$, and suppose $s$ and $s'$ are adjacent. Add the squares $aa's's$ and $bb's's$, subtract $oasb$ and $oa's'b'$, and add the two triangles. Every other edge cancels, so
```math
w(aa')+w(bb')+w(ss')=0 .
```
In a prism the three edges joining the triangles also have sum zero.

Take an ordered pair of opposite edges $e,f$. If they are corresponding sides of the triangles of a prism, then $(w_e+w_f)^2=w_g^2$ for the third joining edge $g$. If they are $aa'$ and $ss'$ above, the same holds with $g=bb'$. A pair is of at most one of these kinds and determines $g$. Let $D_g$ count the ordered pairs assigned to $g$. The sum of $(w_e+w_f)^2$ over all ordered opposite pairs is $2\sum w_e^2$, because $hw=-11w$. This proves `relation_energy`.

Now use $B=4h^2-2h-33+7(\tau h+h\tau)$, which acts on the edge kernel as $627$. Row $e$ of $B(12-h)B$ is at most $122076$ plus terms that count prisms and these configurations. Multiply row $e$ by $1+\tfrac7{250}(2-D_e)$, which is positive because $D_e\le24$. The inequality keeps the total weight on the kernel at least $k$, and the counting terms are absorbed. What remains is
```math
23\cdot627^2\,k\le693\cdot122076\cdot\tfrac{132}{125},\qquad k\le9.88 .
```

This does not continue to $k=0$. The inequality is empty if every $D_e$ equals two. The rook graph has $k=4$ and equality. So does the graph on the 20 vertices of the dodecahedron that joins vertices at distance two. It has valency 6, one triangle on each edge and two common neighbours for each pair at distance two. It is not strongly regular, and its edge kernel has dimension 6 in floating point. So these local rules do not force $k=0$ in every valency. A proof must use the valency 14 or the 99 vertices.

The valency may matter. A Cayley graph on 42 vertices with valency 8 follows the same rules and also has $D_e=2$ on every edge. Its least eigenvalue of $h$ on thin weights is $-3.67$, where a nonzero edge kernel would need $-5$. No example with a nonzero edge kernel and valency above 6 was found, but only a few graphs were tested.

A refinement was also tried. Carry an edge $xy$ by opposite moves along $xa$ and then along $aa'$, where $xaa'$ is a triangle. The result is an edge at $a'$, usually different from the one reached along $xa'$. Let $P$ join each edge to the 24 edges obtained in this way from both of its ends. On paper $\langle w,Pw\rangle\ge\tfrac{49}3|w|^2$ on the edge kernel. Adding $P$ to the test helps when there are few of the configurations above, and the weights help when there are many. With two more counts that were checked only on paper, the numerical forecast is about $7.8$ with none of them and about $8.5$ at the largest number allowed, but between these the better of the two tests stays near $9.3$. So this does not give $k\le8$.

Averages have a further limit. Consider weights with values $0,1,-1$, one edge of each sign at each vertex and opposite edges of opposite sign wherever possible. Each has about 99 nonzero edges out of 693. A test that sees only averages over edges cannot exclude a space spanned by such weights, and it leaves room for about seven dimensions. With $p=0$ this would give at most $m\ge291$. This is a heuristic ceiling, not a theorem. Such weights do not exist when every vertex has one edge of each sign, by [`signed_degrees`](../../lean/Conway99/SignedDegrees.lean), so the true limit of averages may be somewhat lower. To reach $k=0$ one has to exclude a single weight. That note also states a conjectured bound on $h$ which would do this.

## What 330 requires

The request on 30 December was to raise the proved bound from 289 to 330. **It was not proved.** Let $g$ be the number of induced $3\times3$ rook graphs in $G$, called grids. The statements in [GridThreshold](../../lean/Conway99/GridThreshold.lean) assume `G.IsSRGWith 99 14 1 2` and the further hypotheses shown.

| Statement | Further hypotheses | Conclusion |
| --- | --- | --- |
| `threshold_periods` | none | $m\ge330$ if and only if $p\ge32+k$ |
| `threshold_lower` | none | $m\ge288+g$ |
| `threshold_enough` | $g\ge42$ | $m\ge330$ |
| `threshold_upper` | $p\le g$ | $m\le298+g$ |
| `threshold_needed` | $p\le g$ and $m\ge330$ | $g\ge32+k$ |
| `threshold_excludes` | `PeriodsFromGrids`, and $m\ge330$ for every such graph without symmetry | No graph with these parameters has only the identity automorphism and fewer than 32 grids. |

So if $p\le g$, then $288+g\le m\le298+g$ and the dimension follows the number of grids within ten. The inequality $p\le g$ is [conjectured](period_grids.md) for graphs without symmetry and is not proved. In floating point it [holds in all eight graphs on 243 vertices](observation_budget.md#consequence-for-periods-and-grids).

This decides what a proof for all graphs would have to do. It must find 32 grids in every graph without symmetry, or show that no such graph exists. No known argument forces a single grid, and the known inequalities [allow zero prisms](../literature_status.md#before-starting-work), hence zero grids. [Keramatipour](https://arxiv.org/abs/2604.23037) conjectures that a graph with these parameters contains no such subgraph at all. If that conjecture and $p\le g$ both hold, then $m\le298$ for every graph without symmetry. In that case 330 for all graphs is equivalent to the nonexistence of graphs without symmetry. **The natural limit for a bound valid for all graphs is therefore 298, which needs $`k=0`$.**

One further route was tested on paper. The number of zero eigenvalues of an integral matrix can be bounded below when the product of the others, an integer, must be small. For $L^2$ on opposite signs the mean of the nonzero eigenvalues is about 29 when $m=298$, so the product is far above one and nothing follows.

## Where the argument stops

The exact identity leaves only two ways to raise the bound. One is to lower $k$, which can give at most $m\ge298$. The other is to force elements of the period space. The step that fails is the second. No construction of a period is known in a graph without grids and without automorphisms.

This makes the target close to an existence statement about grids. If $p\le g$ holds for asymmetric graphs, as [conjectured](period_grids.md), then 350 requires at least 52 grids in every one of them. [Zhang reports](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) that there are at most 63. Under both statements the target 400 would exclude asymmetric graphs. Neither statement is a Lean input here.

| Approach | Why it stops |
| --- | --- |
| Rules shared by all graphs with one triangle on each edge and two common neighbours for each nonedge | `rook_periods` gives $p=0$ at nine vertices, so these rules alone give no positive bound. A proof must use the parameters 99 and 14. |
| Dimension count for $\Phi$ | The two images have dimensions $`792+k-\dim(\mathrm{farMode}\,3\cap\ker P)`$ and $989-n$ inside a space of dimension 2079. Their sum is at most $1781+k$, so nothing forces them to meet. |
| Moments of the projected shift | A lower bound for the multiplicity of an extreme eigenvalue needs a gap to the rest of the spectrum. The [model with the same dimensions](square_value.md#higher-moments) has multiplicity about 298. |
| Inertia of $PLP$, on paper | For $p=k=0$ the form $\mathop{\mathrm{tr}}(XLX)$ on opposite signs has 791 positive, 626 negative and 662 zero directions. This agrees with the known traces and bounds. |
| Vertex forms | They contribute only the projector $F$, by the [kernel calculation](balanced_dimension.md#triangle-paths). |
| Forms of rank one | They give constants and grids only, by [`single_vector_iff`](../../lean/Conway99/BalancedVectors.lean). A paper argument extends this from rational to complex vectors. Without grids a new test needs rank at least two. |
| Negative forms | In three of the eight graphs below $n=0$, although each has at least 459 grids. The local rules and many grids together do not force a single negative test. |

## Eight graphs with 243 vertices

The [eight graphs of Djematene](observation_budget.md#test-on-eight-graphs-with-243-vertices) have $p$ between 94 and 1484 and between 405 and 1485 grids. Grid sums and traces against automorphisms leave at most 17 classes unexplained in G3 to G8. Labels in $\mathbb F_3$ with zero sum on triangles and equal sums on square diagonals were also tested in G5 to G8. Only the constant label occurs. In G7 one class remains after the total sum is read as well. It takes 97 values with multiplicities divisible by 162. No source was found that would have to occur at 99 vertices.

The two terms of $n+t$ behave differently. In G6, G7 and G8 the only negative form equal on all squares is the projector, so $n=0$ and $p=t$. In G3 and G5 $n=1$. In G1 $n=120$. The cases G2 and G4 were not computed.

The vanishing can be seen one symmetry type at a time. Split the count of periods over the 27 characters $\chi$ of the translation group, so $p=\sum_\chi p_\chi$ and each $p_\chi\ge0$ comes from the same equations with twisted coefficients. Then $p_\chi=0$ for at least eight characters of G6 and six of G7. These are exact upper bounds from ranks modulo $1000003$, which is $1$ modulo $3$, with $k=0$ and the thin dimensions certified in the same computation. Vertices, edges and squares are free orbits of this group, so every character occurs in the functions on them. No construction of periods from such functions that respects isomorphisms and holds for all these parameters can be injective. In G1 the stabilizer of a vertex fixes no element of the square space, and the same is true in the rook graph, so no such construction gives an element of the square space attached to a vertex.

G7 also limits what a uniform construction can do. It has $p=94$, while its two nonconstant eigenspaces have dimensions 132 and 110. A construction valid for all these parameters therefore cannot embed either eigenspace, or the vertex functions, in the period space. The switches in [graph_switches.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/graph_switches.py), run from G3 to G8, lead only to graphs in the list, so no example with less symmetry was available. These are floating-point calculations outside Lean.

## The edge kernel

The other term can still move. On the space of thin edge weights let $h$ sum over opposite edges. An element of the edge kernel has $hw=-(d-3)w$ in valency $d$, the lowest value allowed there.

| | Bound $-(d-3)$ | Least eigenvalue of $h$ on thin weights |
| --- | --- | --- |
| Rook graph | $-1$ | $-1$ |
| Eight graphs on 243 vertices | $-19$ | between $-9.67$ and $-4.00$ |

This suggests $k=0$ at 99, hence $m\ge298$. It is not a proof. A trace test on words in $h$ and the triangle operator, using the moment facts of [the edge gap](edge_gap.md), gives $k\le10.99$ in degrees two and three. Longer words do not help without a new count. If the number of pairs of three-step walks with common ends is at most 17424 for each edge on average, the same test gives $k\le6.3$. If $\mathop{\mathrm{tr}}h^4\le540\cdot693$ it gives $k\le9.9$. Neither count is proved.

There is also a test at single vertices, on paper. For a triangle $T=xab$ let $\rho_T$ send a neighbour $y$ of $x$ outside $T$ to the neighbour reached by carrying the edge $xy$ around $T$ through opposite edges. Let $R_x$ be the sum of these permutations and their inverses over the seven triangles at $x$. It is a symmetric $14\times14$ matrix with row sums 12. The edges with one end in $T$ split into cycles under opposite moves, and $h$ is the sum of the cycle adjacencies over all $T$. An edge-kernel weight has mean cosine $-\tfrac{11}{12}$ on these cycles. The function $4c^3-3c$ is bounded by its concave envelope, so for the columns $c_x$ of the weight
```math
\sum_xc_x^tR_xc_x\le-3.97\sum_x|c_x|^2 .
```
Hence $k=0$ if no $R_x$ has an eigenvalue below $-3.97$ on vectors of sum zero. On 243 vertices the corresponding threshold is $-11.59$. The least eigenvalues found there at 41 vertices of each of seven graphs are never below $-4.00$. Those graphs have many prisms, which add to the diagonal of $R_x$. No bound of this kind is known at 99 vertices, where prisms may be absent.

The count of two-step walks can be sharpened, on paper. Put $\mu=\mathop{\mathrm{tr}}h^3$ and $\theta=\mathop{\mathrm{tr}}\tau h^3$ as in [the edge gap](edge_gap.md), with $\tau$ joining edges of a triangle. Counting the pairs of opposite edges at $e$ that can span a cube gives $\mathop{\mathrm{tr}}h^4\le552\cdot693+7\mu+2\theta$, in place of $576\cdot693+5\mu+\theta$. The new bound is never weaker, since $2\mu+\theta\le24\cdot693$. With the proved prism bound of 849 the trace test then gives $10.90$ instead of $10.99$. Without prisms and bent returns it would give $8.89$.

A second idea does not help. If $\Pi$ projects onto the kernel and $\rho_e=\Pi_{ee}$, then $\Pi_{ef}^2/\sqrt{\rho_e\rho_f}$ is a contraction of trace $k$ on which $h$ averages at least $121/12$. So each kernel dimension forces another direction near $10$. Adding this to the trace test changes the numerical bound by about $0.01$.

On paper, a two-colouring of the vertices has at least nine triangles of one colour, because $A+4I\ge0$ bounds a cut by 445 edges while a colouring without such triangles would cut 462. Therefore no edge-kernel weight with values $0,1,-1$ and two nonzero values on each triangle can have its nonzero edges form a cut. General weights are not covered.

## Prior work

A search on 30 December found no paper on this inequality and no resolution of the existence question. The registries in the project rules were not all searched for this statement, so priority is unchecked.

## Verification

Run `lake build +Conway99.SpectralRelations +Conway99.RookPeriods +Conway99.KernelLoad +Conway99.EdgeNine`. The six statements on 330 are built by `lake build +Conway99.GridThreshold`, use the same three axioms and passed the same replay. A reader who had not seen the proofs found no mismatch and suggested the present stronger forms of `threshold_needed` and `threshold_excludes`. The seventeen statements use only `propext`, `Classical.choice` and `Quot.sound`, and their joint export passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the first nine and confirmed that neither file proves the target without extra hypotheses. That reader also showed that a further statement about uniform bounds held trivially for the empty graph, and it was removed. A second reader translated the three statements on the edge kernel and found no mismatch. A third reader translated the statements on nine dimensions together with the three on the edge kernel. It found no mismatch and proved that `relation_total`, then an inequality, holds with equality. The equality and a first form of `light_edge` were added afterwards and reviewed in the same way. The reader suggested the present form, which adds $w_e\ne0$. The numerical tables come from the following commands.

```sh
roots=(spectral_square_exact spectral_kernel_rank spectral_excess_iff spectral_equivalents
  grids_spectral_relations spectral_relations_grids joint_targets_grids rook_srg rook_periods
  kernel_load kernel_spread kernel_support edge_nine square_lower_nine relation_energy relation_total light_edge)
{
  printf 'import Conway99.SpectralRelations\nimport Conway99.RookPeriods\nimport Conway99.KernelLoad\nimport Conway99.EdgeNine\n'
  printf '#print axioms Conway99.Correspondence.%s\n' "${roots[@]}"
} | lake env lean -j1 --stdin
export_path=$(mktemp)
lake env leanexport Conway99.SpectralRelations Conway99.RookPeriods Conway99.KernelLoad Conway99.EdgeNine -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
cd conway-99/experiments
uv run --no-project --with numpy --with scipy python edge_spectrum.py
uv run --no-project --with numpy --with cvxpy --with clarabel python word_ceiling.py
uv run --no-project --with numpy python wedge_relations.py
uv run --no-project --with numpy --with scipy python load_ceiling.py
uv run --no-project --with numpy --with scipy python negative_forms.py 1 3 5 6 7 8
uv run --no-project --with numpy --with scipy python character_periods.py 6 7
```
