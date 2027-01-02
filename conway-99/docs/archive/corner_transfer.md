# Corner transfer

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek the upper bound $m\le550$ for the [rational square dimension](square_correspondence.md). For background see the [prior work record](../literature_status.md#before-starting-work). Instead of a [rank count by vertices](vertex_relations.md), estimate the least squared norm of an opposed weight taking value one on a given square subject to the equations at its four corners. A lower bound strictly greater than $2079/551$ on the harmonic mean of these costs suffices. For the [periods](balanced_periods.md) the corresponding threshold is $2079/253$. The point of the test is to exploit overlaps of the four sets of equations.

## One corner

Let $x$ be a vertex. Write $N=N(x)$, $`O=V\setminus(N\cup\{x\})`$, $M=A[N,N]$, $C=A[N,O]$, $B=A[O,O]$. For a symmetric far matrix $X$ taking signs $s=\pm1$ on opposite diagonals, write $r_x=X[O,x]$. The two cases use the equation $AX-sXA+(1-s)X/2=0$. Define
```math
 (\Psi_x X)_y=\sum_{a\in N,\ a\not\sim y}X_{ay},\qquad y\in O .
```
Then the column equation is
```math
 \left(B+\tfrac{1-s}{2}I\right)r_x=s\Psi_x X.
```
No square incident to $x$ occurs in $\Psi_x$. An exterior square has at most two corners in $N$. Any two such corners are a matched pair, since otherwise the square would have $x$ as a vertex. Each of the seven matched edges has twelve squares avoiding $x$, so 84 exterior squares have two such corners. Another $14(84-12)-168=840$ have one. The other 1071 have none.

In square coordinates, normalized to one entry per square, let $H_x$ count the 84 double occurrences as undirected edges between the two remaining corners in $O$. Each $y\in O$ belongs to two of these edges. For each of the two neighbors $a$ of $y$ in $N$ there is exactly one square through $y,a$ and the mate of $a$ in $N$. The unused corner lies in $O$ because it cannot be in $N$ or equal to $x$. This gives
```math
 \Psi_x\Psi_x^*=12I+sH_x.
```
The two rows have coefficients of relative sign $s$. For the opposite case the Gram matrix of the full 84 equations is therefore
```math
 (B+I)^2+12I-H_x=25I+B+2J-C^t C-H_x .
```
These are paper calculations. The decisive quantity is the overlap between the external parts when the four versions of the same coordinate are combined.
