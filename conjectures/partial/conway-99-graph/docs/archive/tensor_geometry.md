# Tensor geometry

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. Let $G$ be a graph with Mathlib parameters $99,14,1,2$ and adjacency matrix $A$, so $A^2+A=12I+2J$. The [spectral target](spectral_relations.md) is $m\ge350$ for the dimension $m$ of the square space. The task here was to state it as a problem in geometry, with tensors, and to look for new input there.

**The translation is proved in Lean. It gives equivalent statements and no better bound than $m\ge289$.**

## The points

The standard basis of $\mathbb R^{99}$ is a regular simplex. Project it to the eigenspaces of $A$ at $3$ and $-4$, of dimensions 54 and 44. Vertex $x$ gives points $u_x\in\mathbb R^{54}$ and $v_x\in\mathbb R^{44}$, the two shadows of the simplex. Their inner products depend only on adjacency.

| Pair | $u_x\cdot u_y$ | $v_x\cdot v_y$ |
| --- | --- | --- |
| $x=y$ | $6/11$ | $4/9$ |
| Adjacent | $9/77$ | $-8/63$ |
| Not adjacent | $-2/77$ | $1/63$ |

These are `positive_product` and `negative_product`.

## Square tensors

A square $xuyv$ has diagonals $xy$ and $uv$. Write $a\odot b=a\otimes b+b\otimes a$ and attach to the square the pair of tensors
$$
\sigma=\big(u_x\odot u_y-u_u\odot u_v,\ v_x\odot v_y-v_u\odot v_v\big)
\in(\mathbb R^{54})^{\otimes2}\oplus(\mathbb R^{44})^{\otimes2}.
$$
There are 2079 squares.

| Statement in [SquareTensors](../../lean/Conway99/SquareTensors.lean) | Content |
| --- | --- |
| `square_tensor_rank` | The square tensors span a space of dimension $2079-m$. |
| `square_tensor_target` | $m\ge c$ if and only if they span at most $2079-c$ dimensions. |
| `square_tensor_bound` | They span at most 1790 dimensions. |

So **the target 350 says that the 2079 square tensors lie in a space of dimension 1729**, and 298 says 1781.

The proof takes signs $s_Q$ on squares as a symmetric matrix $X$. The relation $\sum s_Q\sigma_Q=0$ says that both diagonal blocks of $X$ on the two eigenspaces vanish. The pairing with the forms in [`mode_orthogonal`](../../lean/Conway99/BalancedCancellation.lean) shows that such an $X$ lies in the square space.

On paper the edge kernel has a similar description. Its dimension $k$ is the number of linear relations among the 792 tensors $(u_x\odot u_y,v_x\odot v_y)$ of the edges and vertices. This uses that $51$ is not an eigenvalue of $A$. In the rook graph the corresponding number is an eigenvalue, and there are four more relations.

## Tilts of a plane

Move the 44-dimensional plane inside $\mathbb R^{98}$ to first order. The velocity of $v_x$ is $Mu_x$ for a linear map $M:\mathbb R^{54}\to\mathbb R^{44}$, so there are $54\cdot44=2376$ independent tilts. The following are theorems in [SimplexShadows](../../lean/Conway99/SimplexShadows.lean).

* **`square_tilts`.** The square space is the space of tilts that keep, to first order, every radius $|v_x|$, every edge length $|v_x-v_y|$, and in every square the distance between the midpoints of the two diagonals.
* **`kernel_tilts`.** The edge kernel is the space of tilts that keep every radius and every distance between distinct nonadjacent points.
* **`shadow_rigid`.** A positive semidefinite matrix with the radii of the points $u_x$ and their inner products at distinct nonadjacent pairs is the full Gram matrix of the $u_x$.

The midpoints enter through Euler's theorem on quadrilaterals. The squares of the four sides add up to the squares of the two diagonals plus four times the squared distance of the midpoints. With fixed sides, the diagonals can only trade length.

The last theorem is stated for rational matrices. The same argument over $\mathbb R$ says that points in any dimension with these radii and nonedge lengths are congruent to the $u_x$. So an edge kernel weight can never be a finite motion of that shadow. It can only be a first-order one. This does not exclude it, since a rigid framework may still have first-order motions.

## Closed polygons

Give each edge $e$ a vector $w_e\in\mathbb Q^r$, the same in both directions, so that the vectors around every triangle and every square add up to zero. The faces of the graph then become closed polygons in space.

| Statement in [EdgePolygons](../../lean/Conway99/EdgePolygons.lean) | Content |
| --- | --- |
| `polygons_iff` | Such an assignment is the same as $r$ weights in the edge kernel. |
| `polygon_dimension`, `polygon_exists` | The largest $r$ for which the vectors can span $\mathbb Q^r$ is $k$. |
| `polygon_nine` | $r\le9$ if the vectors span. |
| `load_tensor` | $\sum_eD_e\,w_e\otimes w_e\le2\sum_ew_e\otimes w_e$ in every direction, with the loads $D_e$ of [the previous note](spectral_relations.md#at-most-nine-dimensions). |
| `vertex_tensor` | At each vertex $x$, $60\sum_yw_{xy}\otimes w_{xy}\le\sum_z\sum_yw_{zy}\otimes w_{zy}$ in every direction. |

In this picture a square with sides $a,b,c,d$ has $a+c=-(b+d)=\delta$, and $|\delta|/2$ is the distance between the midpoints of its diagonals. The sum of $|\delta|^2$ over all squares is half the sum of $|w_e|^2$ over all edges. The squares are therefore close to parallelograms on average. The statement $k=0$ says that no nonzero arrangement of this kind exists.

## What the geometry does not give

These points are on paper.

* **A count that fails.** The square tensors span $1781-p+k$ dimensions, where $p$ is the dimension of the period space. The edge and vertex tensors span $792-k$. The ambient space of symmetric tensors has dimension $1485+990=2475$. If the two families were orthogonal after a change of sign, then $p\ge98$ and the target would follow. They are orthogonal only when the constant coordinate of each point is kept as a third block, and the count then puts no condition on $p$. For 243 vertices the false count would give $p\ge242$, while $p=94$ in the graph G7 below.
* **Rigidity.** The matrix $4I+(J-I-A)$ is a positive semidefinite stress on the nonedges with kernel $\mathbb R^{54}$. It proves `shadow_rigid` and blocks every edge kernel weight at second order. It has no effect at first order.
* **Areas.** For two weights in the edge kernel the commutator of their matrices commutes with $A$. Its entries on edges are the areas of the triangles, and on nonedges they vanish when the square is a parallelogram. For $k\ge2$ this relates areas to the $\delta$. It is empty for $k=1$.
* **Cubic tensors.** The sum of $w_1\otimes w_2\otimes w_3$ over the triangles, symmetrized, is zero, because every odd trace of edge kernel matrices vanishes. No sign follows.
* **Deformations.** The dimension $p$ counts pairs of quadratic forms on the two spaces, up to those coming from edges, that give equal values on the two diagonals of every square. No such pair is known that exists in every graph with these parameters.

## Numerical check

[tensor_ranks.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/tensor_ranks.py) forms the tensors and counts their relations in floating point.

| Graph | Relations among square tensors | Relations among edge and vertex tensors |
| --- | --- | --- |
| Rook graph, 9 vertices | 4 of 9 | 8 of 27 |
| G7, 243 vertices | 1250 of 13365 | 0 of 2916 |

For G7 the first number is $1156+94$, as [found before](spectral_relations.md#eight-graphs-with-243-vertices) by other means. For the rook graph the second is $k+4$ with $k=4$.

## Verification

Run `lake build +Conway99.SquareTensors +Conway99.EdgePolygons +Conway99.SimplexShadows`. The sixteen statements below use only `propext`, `Classical.choice` and `Quot.sound`, and their joint export passed `leanchecker-paranoid --from-export`. A reader who had not seen this note translated all of them and found no mismatch with the descriptions above. The conditions on tilts are first-order, and the span of the square tensors is taken for the pairs jointly. The search for prior work did not cover this formulation, so priority is unchecked.

```sh
roots=(positive_product negative_product square_relations square_tensor_rank square_tensor_target
  square_tensor_bound polygons_iff load_tensor vertex_tensor polygon_dimension polygon_nine
  polygon_exists mixed_tilts square_tilts kernel_tilts shadow_rigid)
{
  printf 'import Conway99.EdgePolygons\nimport Conway99.SimplexShadows\n'
  printf '#print axioms Conway99.Correspondence.%s\n' "${roots[@]}"
} | lake env lean -j1 --stdin
export_path=$(mktemp)
lake env leanexport Conway99.EdgePolygons Conway99.SimplexShadows -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python tensor_ranks.py 0 7
```
