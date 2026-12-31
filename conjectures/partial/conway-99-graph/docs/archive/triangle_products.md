# Triangle products

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek
$$
450\le m\le550,\qquad m=\dim_{\mathbb Q}\mathrm{squareSpace}(G).
$$
The [prior work record](../literature_status.md#before-starting-work) reports the existence question open. By [the period identity](balanced_periods.md) the two targets read $152\le p-k\le252$. The [earlier product check](edge_rank.md#where-this-test-stops) concerns multiplication of two solutions. Here the multiplication comes from the triangle through an edge.

Let $T_x$ be the adjacency matrix of the matching on $N(x)$, extended by zero. The multiplication of basis vectors $e_x e_y=T_xe_y$ returns the third vertex of the triangle for an edge, zero otherwise. Write $P_x=T_x^2$. Then $\sum T_x=A$, $P_x$ projects to $N(x)$ and $T_x A T_x=T_x$. On far matrices $X$,
$$
\sum_x P_x X P_x=2X,\qquad
\mathcal T X=\sum_x T_x X T_x .
$$
Each term of the latter sum switches the two labels of a nonedge to their mates at their common neighbor $x$, so this is adjacency on the [tracks](wedge_graph.md). On antisymmetric matrices the order of the two labels matters.

Use the four corner equations of each square to compare global multiplication by $A$ with multiplication by the individual $T_x$. Test whether combinations of these operations carry solutions to new ones, and whether they constrain the two ranks in the [eigenspace calculation](edge_readings.md#reading-one-eigenspace-first). A rank criterion alone does not establish either numerical bound.

## Four choices of sign

Require $XA$ to vanish on edges, independently of the two signs. In the first two columns take equal diagonals and in the last two take opposite diagonals. The headings $C$ and $M$ use $AX=XA$ and $AX+XA+X=0$, respectively. These are modular dimensions on the [published examples](observation_budget.md#test-on-eight-graphs), computed outside Lean at the primes 65539 and 1000003. Both agree. The first column counts quiet periods. Reversing the square sign while retaining commutation need not give the same number.

| Graph | $C_+$ | $M_+$ | $C_-$ | $M_-$ |
| --- | ---: | ---: | ---: | ---: |
| G0 | 0 | 0 | 1 | 0 |
| G1 | 704 | 1408 | 2013 | 880 |
| G2 | 45 | 2 | 182 | 0 |
| G3 | 75 | 2 | 93 | 0 |
| G4 | 159 | 56 | 182 | 56 |
| G5 | 120 | 28 | 81 | 34 |
| G6 | 5 | 0 | 1 | 0 |
| G7 | 6 | 0 | 1 | 0 |
| G8 | 13 | 0 | 19 | 0 |

## Multiplication tests

For a single sampled solution $X$ consider the five matrices
$$
 X,\quad AX+XA,\quad \mathcal T X,\quad
 \sum_i (T_i X P_i+P_i X T_i),\quad
 \sum_{ij} X_{ij} T_i A T_j.
$$
The [program](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/triangle_products.py) records their rank and the ranks of their images under the support test, each square sign, each adjacency equation and the two complete systems. For a sampled period in G7 their rank is five, and the complete commuting system has rank four on them. For the sampled mixed solution their rank is four and the complete mixed system has rank three. Thus the original line accounts for all solutions of the original kind in the indicated span. This blocks obtaining a universal new independent solution from that span. A more promising way to use the triangle algebra is to replace $T_i$ by slices of a [fully symmetric cubic](cubic_pencil.md).

```sh
cd conjectures/partial/conway-99-graph/experiments
for p in 65539 1000003
do
  uv run --no-project --with python-flint --with numpy --with scipy python -B triangle_products.py --linear --prime "$p" 0 1 7 6 8 4 5 3 2
done
uv run --no-project --with python-flint --with numpy --with scipy python -B triangle_products.py 0 7 1
```
