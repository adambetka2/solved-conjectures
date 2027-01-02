# Fourth powers on edges

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For any finite graph with Mathlib parameters $99,14,1,2$ seek $301\le m\le400$ for the [rational square dimension](spectral_relations.md). We have $m+k=298+p$ with $k$ the dimension of `edgeKernel` and $p$ that of `periodSpace`. Removing $k$ would still leave $p\ge3$ to prove. The [flag approach](flag_moves.md) tests the low end of the opposite edge adjacency $H$ on thin weights. Here test the high end on entrywise squares.

Write $w$ for an element of the rational edge kernel. Its entries are symmetric, sum to zero around every triangle and square, and satisfy $Hw=-11w$ by [edge_action](../../lean/Conway99/EdgeKernel.lean). Write $b_e=w_e^2$. With each unordered pair counted once put
```math
 D(b)=\sum_{e,f\text{ opposite}}(b_e-b_f)^2,\quad
 T(b)=\sum_{e,f\text{ in one triangle}}(b_e-b_f)^2.
```
Test the implication
```math
 \Big(\forall b,\quad 3D(b)\ge 4T(b)\Big)\quad\Longrightarrow\quad k=0 .
```
It is enough to check the hypothesis on the squared entries of edge kernel elements. The [opposite move estimates](transport_energy.md) there concern triangle-constant or oriented weights. The test here concerns symmetric weights that can vary within a triangle.

## Proposed argument

For $a+c+d=0$ one has
```math
 (a^2-c^2)^2+(c^2-d^2)^2+(d^2-a^2)^2=a^4+c^4+d^4 .
```
Consequently $T(b)=\sum_e w_e^4$. On an opposite pair use
```math
 3(a^2-c^2)^2+(a+c)^4=4(a+c)(a^3+c^3).
```
The sum of $w_e+w_f$ over the twelve opposites $f$ of $e$ is $w_e$. This gives
```math
 3D(b)+\sum_{e,f\text{ opposite}}(w_e+w_f)^4=4T(b).
```
A zero fourth-power term forces $w_e+w_f=0$ everywhere, hence $w_e=0$ by the same sum rule. Thus the comparison is strict in the wrong direction for every nonzero $w$.

## Numerical check

The matrix of $D-4T/3$ is $(d-2)I-H-4Q$ where $d$ is the degree and $Q$ removes triangle averages. [edge_powers.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/edge_powers.py) gave the following floating-point eigenvalue counts on the [published examples](observation_budget.md#test-on-eight-graphs), using $10^{-8}$ as the tolerance for zero. None of these counts is a Lean proof.

| Graph | Negative | Zero | First positive |
| --- | ---: | ---: | ---: |
| Rook | 12 | 2 | 3.000 |
| G1 | 0 | 11 | 11.000 |
| G2 | 0 | 2 | 5.255 |
| G3 | 0 | 2 | 0.972 |
| G4 | 0 | 3 | 3.185 |
| G5 | 0 | 2 | 4.000 |
| G6 | 0 | 1 | 1.157 |
| G7 | 0 | 1 | 1.322 |
| G8 | 0 | 1 | 1.005 |

From `experiments` use `uv run --no-project --with python-flint --with numpy --with scipy python -B edge_powers.py 0 1 2 3 4 5 6 7 8`.

## Lean statements

[PowerComparison](../../lean/Conway99/PowerComparison.lean) proves `power_triangle_sum`, `power_opposite_row`, `power_identity` and `power_strict`. The Lean sums use darts. Each unordered triangle pair occurs twice in `triangleChange`. Each unordered opposite pair occurs four times in `oppositeChange` and `oppositeFourthLoss`. Hence the coefficient 8 on the triangle term corresponds to 4 above.

The proposition `PowerComparison h` compares all symmetric rational edge functions. Under that hypothesis `power_kernel_zero` gives `edgeKernel G = ⊥` and `power_square_rank` gives $m=298+p$. No proof of the proposition for $99$ vertices is supplied here. The proofs use the local triangle equation and the eigenvalue $-11$, so the implication alone gives no upper estimate on the periods.

`lake build +Conway99.PowerComparison` compiled the file. Nine statements used only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay using `leanchecker-paranoid --from-export` succeeded. A proof-blind reviewer translated the four main statements, including the dart factors, and checked the hypotheses against the original problem.
