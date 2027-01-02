# Triangle slides

The target remains nonexistence of a strongly regular graph with parameters
$(99,14,1,2)$, including a graph with trivial automorphism group. See
[Conway, Problem 2](https://oeis.org/A248380/a248380.pdf) and the
[prior work comparison](../literature_status.md#before-starting-work).
The [parameter table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists the case as open. Forcing $m\ge301$ would bring the lower bound
past 300. Contradiction requires a strict crossing with an upper bound.

## Target

Let $A$ be the adjacency matrix. Work over the rationals. A slide weight
$X$ is symmetric, vanishes on edges and the diagonal, agrees on the two
diagonals of every induced square, and satisfies
$X_{iy}=X_{iz}$ whenever $xyz$ is a triangle and $i\sim x$.
No automorphism hypothesis enters this definition. Set
$E_{xy}=(XA)_{xy}/2$ on edges, zero elsewhere, $r=X\mathbf1/4$,
and $Z=X+E+\mathop{\mathrm{diag}}r$.

The first target is $AZ=3Z+\mathbf1 r^\top$. The second is
$\dim H\le\dim P$ for any space $H$ of slide weights with
$\sum r_i=0$ on which
$3\langle X,Y\rangle-4\langle E_X,E_Y\rangle$ is nondegenerate.
Here $P$ is the rational period space. With $k\le9$ the target
$m\ge301$ follows if $\dim H\ge12$.

The proposed approach extends [the grid tests](grid_tests.md).
For a triangle, its 36 external neighbors induce a cubic graph.
A slide weight is constant along its edges when evaluated against
the two nonadjacent poles. The negative spectral projection can therefore
be tested locally, as in [outer modes](outer_modes.md). Summing those
local functions through a pole should give the corresponding column of $Z$.
The rank step pairs $Z$ against a witness annihilating the existing tests.

## Lean statements

[SlideWeights](../../lean/Conway99/SlideWeights.lean) fixes the definitions.
The definition of `slideEdge` symmetrizes $(XA)_{ij}/2$. On a slide
weight that symmetrization is redundant by `Slide.exchange` and
`Slide.edge_val`. The definition of `circuit` asks for a simple 4-cycle,
which is induced here since adjacent vertices have only one common neighbor.

[SlidePoles](../../lean/Conway99/SlidePoles.lean) proves `Slide.pole_lift`.
For $T$ a triangle, `Slide.pole_value` gives a common edge value $d$.
Define $g_T$ to be $d$ on $T$, half the sum of the three entries against
$T$ on its external neighbors, and zero elsewhere. The three entries at
an external neighbor have the form $0,a,a$. Along an edge in the fringe
the values agree by the slide rule for a shared pole and the square rule
for two different poles. The fringe is cubic, so $Ag_T=3g_T+d\mathbf1$
on it. The pole equations give $Ag_T=4d$ on $T$ and $\sum g_T=9d$.
Consequently the orthogonal projection of $g_T$ onto the $-4$ eigenspace
vanishes on the support of $g_T$. Its squared norm is zero. This proves
the equation at all 99 vertices.

[SlideLift](../../lean/Conway99/SlideLift.lean) proves `Slide.pole_column`
and `slide_extension`. Summing the local vectors over the 14 neighbors
of $x$, thus using every triangle at $x$ twice, gives $4Ze_x$.
The global equation follows by linearity.

For a centered slide, [SlideWitness](../../lean/Conway99/SlideWitness.lean)
uses the matrix
```math
U_X=27Z_X-63E_X-315\mathop{\mathrm{diag}}(r_X)
  +16(r_X\mathbf1^\top+\mathbf1 r_X^\top).
```
By `Slide.witness_tests` it pairs to zero with every old test.
For any slide $Y$, `Slide.witness_pair` gives
$\mathop{\mathrm{tr}}(U_X Z_Y)=9(3\mathop{\mathrm{tr}}(XY)-4\mathop{\mathrm{tr}}(E_XE_Y))$.

[SlideRank](../../lean/Conway99/SlideRank.lean) proves `slide_rank`,
`slide_lower` and `slide_twelve`. For every `SlideFamily` $H$,
```math
\dim H\le p,\qquad 289+\dim H\le m,\qquad
\dim H\ge12\ \Longrightarrow\ m\ge301 .
```
A family with 12 dimensions has yet to be forced.

The five modules built with `lake build +Conway99.SlideRank`.
All 50 lemma and theorem axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`. A single `leanexport` of those
declarations passed `leanchecker-paranoid --from-export`. An independent
statement review checked the two targets and the explicit hypotheses.

## Size diagnostic

Connect two squares if they occur among the four choices of endpoints
in a pair of triangles meeting at a vertex. The slide condition says
precisely that the square weights are constant on the connected components.
The following sizes come from the component calculation in
[the wedge program](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/wedge_differences.py), on fixed
examples only. The spectral extension above uses the specific eigenvalue
3 at 99 vertices.

| Example | Components with 9 squares | Other component sizes |
| --- | ---: | ---: |
| G0 | 1 | none |
| G1 | 1485 | none |
| G2 | 405 | 9720 |
| G3 | 621 | 7776 |
| G4 | 837 | 5832 |
| G5 | 675 | 7290 |
| G6, G7 | 459 | 9234 |
| G8 | 513 | 8748 |

Thus in these examples the components offer at most one direction beyond
the grid weights before centering. This is a reason to look for more
general weights when few grids are available. It gives no lower bound for
the number of components at 99 vertices.
