# Choosing diagonals and lifting the equations

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean), covering every graph with Mathlib parameters $99,14,1,2$ including graphs without symmetries. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. For $m$ the rational dimension of `squareSpace` seek $450\le m\le550$. A strict crossing would contradict existence. See the [literature record](literature_status.md#before-starting-work).

Use the [exterior test](boundary_turns.md#reading-only-exterior-squares) at a triangle $H$. It gives $s$ active squares, $E$ exterior squares, and $r$ ordered adjacent pairs among the fringe neighbors summed over exterior points. On every inactive square select either diagonal. The choices need not be consistent between squares. Take a pair $X,Y$ from the rational square space and its [commuting dual](archive/balanced_dimension.md) respectively. Require $X+Y$ to vanish on the selected diagonals and $X$ to vanish on the exterior squares. The intended bound for the dimension $d$ of such pairs is
$$
 2m+s\le2012+E+d,\qquad 16m+7r\le7816+8d .
$$
Thus $8d\le999+7r$ would give $m\le550$. In particular $d\le124$ suffices for any triangle. The cost term can be reduced by omitting inactive prescriptions or requiring zero on only a subset of the exterior squares. For example, using only $e$ exterior squares costs $e$ in place of $E$. With $s\ge1260$, the target for $m<450$ becomes $e+d\le147$. This requires a bound on the enlarged space.

The first objective is an integral decomposition. If $W=X+Y$ is integral, then $X$ and $Y$ should already be integral. In fact
$$
  [A,[A,W]]=49 X,\qquad
  W_{ij}-W_{uv}=2X_{ij}
$$
when $ij,uv$ are the two diagonals of a square. Thus both $49X$ and $2X$ are integral, and $49-24\cdot2=1$. The conditions on the selected diagonals become independent of the choices modulo two. Higher powers of two can distinguish the choices. The aim is to bound $d$ by the dimension of binary solutions which lift to a chosen modulus. All estimated upper bounds on these lifting dimensions are separate questions.
