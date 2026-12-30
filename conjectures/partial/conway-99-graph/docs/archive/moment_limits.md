# What trace bounds can reach

## Question on 30 December 2026

Keep the [locked statement](../../lean/Conway99/MathlibStatement.lean) and the [square space](square_correspondence.md) of dimension $m$ for graphs with parameters $99,14,1,2$. The best ceiling in Lean is $m\le723$, by [`gap_ceiling`](../../lean/Conway99/RunTotal.lean). The target is a bound near 450. This note measures how far each order of trace argument could go, so that work is spent on one that can reach the target.

**Everything here is numerical. No bound on $m$ is proved in this note.**

## The two subspaces

Let $\mathcal S$ be the symmetric matrices supported on nonadjacent pairs with equal entries on the two diagonals of every square, of dimension 2079. Let $\mathcal K$ be the symmetric matrices commuting with $A$ and with zero row sums, of dimension 2475. The [centered dual space](balanced_periods.md) is $\mathcal S\cap\mathcal K$. It contains the edge shifts, of dimension $364-k$, and the periods, of dimension $p$, with $m+k=298+p$.

A trace bound takes a polynomial $f\ge0$ on $[0,1]$ with $f(1)=1$ and uses $\dim(\mathcal S\cap\mathcal K)\le\operatorname{tr}f(\Pi_{\mathcal S}\Pi_{\mathcal K}\Pi_{\mathcal S})$. With $d$ moments known, $f$ has degree $d$. Two versions were measured.

* **Plain.** The pair $\mathcal S,\mathcal K$ as above.
* **Edges exact.** Replace $\mathcal K$ by its subspace of matrices that already vanish on the diagonal and on edges.

## Measurements

The columns give the best bound possible from the exact first $d$ moments. Each entry was measured on a 243-vertex graph and carried to 99 vertices by a model of two subspaces in general position with the same dimensions, after removing the edge shifts. The model is within a factor 1.6 for four moments at 243 vertices. The scaled values are forecasts.

| Forecast for $m$ | $d=2$ | $d=3$ | $d=4$ | $d=5$ | $d=6$ |
| --- | --- | --- | --- | --- | --- |
| Plain, G1 and G3 to G8 | 769–781 | 627–640 | 539–547 | 491–498 | 448–462 |
| Edges exact, G1 and G3 to G8 | 668–671 | 527–534 | 469–481 | 418–426 | 391–407 |

G2 was not run, because its symmetry group is too small for the block computation.

Two conclusions:

1. **Two moments cannot give 450.** All bounds proved so far use two moments with corrections. The forecast for that order is near 670.
2. **Four or five moments with the edges treated exactly would.** The values hardly depend on the graph, although the graphs have between 459 and 1485 grids.

## The step that fails

Let $\sigma$ exchange the diagonals of each square and let $V$ move one or both ends of a pair along an edge. The third moment contains $\operatorname{tr}(\sigma V)^3$, the number of closed rings of three squares in which consecutive squares are joined at both ends of a diagonal. The fourth moment contains the same count for four squares. The rules of the graph determine the number of rings of two squares up to a term that comes almost entirely from prisms and cubes. They are not known to determine it for three.

* In the seven graphs the third moment is not a combination of the numbers of prisms, cubes and grids. The best fit leaves about 5 percent of its variation.
* The ring count enters the bounds for $\mathcal S$ and for the opposite sign space in the same direction, so combining the two does not cancel it.
* The agreement between the seven graphs is evidence for a common value. It is not a proof for a graph with 99 vertices.

**Missing statement.** An upper bound for the number of closed rings of three squares, valid for every graph with parameters $99,14,1,2$ and within a few percent of the value in general position. The same for four squares would bring the forecast below 485.

## A barrier for local rules

In G1 one has $p+1=\tfrac19\cdot13365=1485$, the number of grids. G1 satisfies the same local rules, one triangle on each edge and two common neighbors for each nonadjacent pair. So an inequality $p+1\le c\,N$ in the number $N$ of squares, derived from these rules for all degrees, has $c\ge\tfrac19$. At 99 vertices $c=\tfrac19$ reads $m\le528-k$. A proof of 450 therefore has to use the parameters 99 and 14, or the [bound on the number of grids](period_grids.md). The trace bounds above do use them.

The equality in G1 has a simple reason. For a character of its translation group that is trivial on $a$ of the eleven lines, the periods and the constant have total dimension $\binom a2$. This counts pairs of lines, hence grids. It gives no rule for graphs in which some pairs of lines do not span a grid.

## Reproduction

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python -B moment_limits.py 1 3 4 5 6 7 8
```

The first two lines of output are the model alone. The comparison with earlier values is in [edge weights](edge_rank.md) and [the dual side](dual_ceiling.md). No search of prior work was made for this comparison.
