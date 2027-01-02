# Repeated edge readings

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. For every finite graph with Mathlib parameters $99,14,1,2$ seek $301\le m\le400$ on [rational square weights](square_correspondence.md).

Write $D$ for centered symmetric matrices supported on nonedges with opposite values on the two diagonals of every square. Put $L(X)=AX+XA+X$ and write $P$ for the opposite-sign projection. Use the reading $O(X)$ given by the edge entries of $L^2X$ and the two operations $T=PL$ and $K=PL^2$. Measure $O$ on $X,TX,KX$, then on all four products of length two. Continue inductively. Seek the interval by proving the seven readings together have rank at least 1581 and bounding the error left after reading. In particular test whether an element surviving a finite depth is, modulo a true square weight, undetected by reading $XA$ on edges at the preceding depth. This gives a separate error test at any depth.

## What the readings recover

Let $Z$ be the space of opposed matrices for which $XA$ vanishes on edges. Write $M=\ker(L|_D)$, $m=\dim M$ and $\ell=\dim(M\cap Z)$. Define

$$
R_0=D,\qquad
R_{i+1}=R_i\cap\ker O\cap T^{-1}R_i\cap K^{-1}R_i,\qquad
H_i=R_i\cap Z.
$$

* [`reading_dimension`, `reading_rank` and `reading_first`](../../lean/Conway99/ReadingRanks.lean) give $\dim D=1981$, $\mathop{\mathrm{rank}}(O|_D)\le594$ and $R_1=D\cap\ker O$. The edge values have zero row sums by $L^3X=49LX$. In particular $\dim R_1\ge1387$.
* [`reading_force_zero`](../../lean/Conway99/ReadingSpace.lean) uses $`\langle X,KX\rangle=\|LX\|^2`$ on opposed matrices. By [`reading_hidden_step` and `reading_interval`](../../lean/Conway99/ReadingSteps.lean), $T(R_{i+1}),K(R_{i+1})\subset H_i$ and

$$
\dim R_{i+1}+\ell-\dim H_i\le m\le\dim R_{i+1}.
$$

Indeed $K(R_{i+1})$ has dimension $\dim R_{i+1}-m$ and is orthogonal to $M$. The bound on it can use any further restriction on the forced images.

* [`reading_limit_split` and `reading_limit_edges`](../../lean/Conway99/ReadingLimit.lean) show that the space surviving all readings is
$R_\infty=M\oplus K(R_\infty)$ with $K(R_\infty)\subset Z$. Every survivor agrees with a solution on all entries of $XA$ at edges. By `reading_stable`, $H_{i+1}=H_i$ implies $R_{i+1}=R_\infty$. By `reading_finish`, $H_i\subseteq M$ implies $R_{i+1}=M$.
* [`reading_three_count`, `reading_three_defect` and `reading_three_targets`](../../lean/Conway99/ReadingCount.lean) concern the rank $r$ of $(O,OT,OK)$ on $D$ and $e=\dim K(R_2)$. They give $r+\dim R_2=r+e+m=1981$. Thus the target is exactly $1581\le r+e\le1680$. The sufficient conditions $1581\le r$ for the upper bound and $r+\dim H_1\le1680+\ell$ for the lower bound remain open. The three readings lose at least 90 ranks relative to $3\cdot594$ by `reading_three_loss`.

## Diagnostic on fixed graphs

[`edge_readings.py`](../../experiments/edge_readings.py) reads the published examples in [`sister_graphs.py`](../../experiments/sister_graphs.py). G0 is the rook graph. All dimensions below agree modulo 1,000,003 and 65,539. They are experimental data.

| Graph | $D$ | $R_1$ | $R_2$ | $R_3$ | $M$ | $H_0$ | $H_1$ | $H_2$ | $H_3$ | $\ell$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| G0 | 5 | 5 | 5 | 5 | 4 | 1 | 1 | 1 | 1 | 0 |
| G1 | 13123 | 10923 | 7975 | 7447 | 2640 | 10703 | 8503 | 6215 | 5687 | 880 |
| G2 | 13123 | 10698 | 5890 | 1545 | 1534 | 10693 | 8268 | 3510 | 9 | 0 |
| G3 | 13123 | 10694 | 5849 | 1594 | 1580 | 10693 | 8264 | 3429 | 6 | 0 |
| G4 | 13123 | 10697 | 5901 | 1819 | 1769 | 10694 | 8268 | 3472 | 94 | 56 |
| G5 | 13123 | 10694 | 5851 | 1560 | 1536 | 10693 | 8264 | 3421 | 58 | 34 |
| G6 | 13123 | 10693 | 5833 | 1304 | 1304 | 10692 | 8262 | 3402 | 0 | 0 |
| G7 | 13123 | 10693 | 5833 | 1250 | 1250 | 10692 | 8262 | 3402 | 0 | 0 |
| G8 | 13123 | 10693 | 5833 | 1327 | 1327 | 10692 | 8262 | 3402 | 0 | 0 |

In G6 through G8 all seven readings together give exactly the solution space. In G2 through G5 the excess is 11, 14, 50 and 24. In G1 it is 4807, and all 4807 dimensions can already be accounted for by the excess of $H_3$ over $\ell$. Thus further depth alone need not remove them.

For a centered matrix of valency $d$ one has $L^2X=2(d-2)X+LX+2AXA$. On the opposed space $LX$ vanishes on edges. This allows $O$ to be replaced by the edge values of $AXA$ and the two operations by $2P(AX+XA)$ and $2P(AXA)$. They give the same successive joint kernels, since each step starts on a surviving centered subspace. The script prints dimensions after centering, after each successive reading in breadth-first order, then after imposing the original equation. The second row also imposes $Z$. Use `--branch` for direct modular products or `--stream` for products with a magnitude check and successive restrictions of the domain.

```sh
cd conway-99/experiments
for p in 1000003 65539
do
  uv run --no-project --with python-flint --with numpy --with scipy python -B edge_readings.py --stream --prime "$p" 0 1 3 4 5 6 7 8 2
done
```

`lake build +Conway99.ReadingCount` compiled the five modules. Axiom checks on the 46 declarations found only `propext`, `Classical.choice` and `Quot.sound`. A separate export passed `leanchecker-paranoid --from-export`. A reader given the statements without the proofs checked the definitions and the main conclusions.

## A limit to three readings

For the same unrestricted graph and rational spaces, write $F$ for projection onto the $-4$ eigenspace and $n$ for the dimension of [`negativeTests`](balanced_dimension.md#negative-eigenspace-test). Test
```math
B=\{X\in D:FXF=0\},\qquad \dim B=1090+n,\qquad
\dim R_2\ge496+n .
```
The reason to try this is that on $B$, $LX$ lies wholly in the positive block, so $O=0$ and $K=7T$. Only $OT$ can be new, and its rank is at most 594. If this succeeds one needs an additional rank of at least $96+n$ beyond the three readings to reach 400. [`negative_rank`](../../lean/Conway99/BalancedForms.lean) and [`negative_potentials`](../../lean/Conway99/BalancedCancellation.lean) supply the initial dimension count. The [recent ring calculation](ring_patterns.md) bounds $m$ by 723 using a different rank test.

[`ReadingModes.lean`](../../lean/Conway99/ReadingModes.lean) proves this limit. `reading_positive_iff` identifies $B$ with the orthogonal complement of $P$ of the whole negative block inside the full 2079-dimensional sign space. `reading_positive_rank`, `reading_positive_shift`, `reading_positive_step` and `reading_positive_count` give the two counts and the identity above. `reading_three_limit` gives
```math
r+n\le1485,\qquad \dim R_2\ge496+n .
```
Thus the three readings lose at least $297+n$ ranks relative to $3\cdot594$. `reading_four_needed` says $m\le400$ requires $e\ge96+n$. This is a necessary bound on the full residual rank of $K$. It does not assert that four more edge readings realize the rank. To certify the upper bound with seven readings, their increment must reach $1581-r$.

All nine declarations compiled with `lake build +Conway99.ReadingModes`, use only the three standard axioms, passed the independent kernel replay and received a proof-blind statement check for the seven main claims.

## Reading one eigenspace first

The revised targets on 30 December are $450\le m\le550$ with the same graph and coefficient field. Consider the positive projection $E$ at eigenvalue 3, and set
```math
B_-=\{X\in D:EXE=0\},\quad
n_+=\dim\{Y=Y^t:AY=3Y,\ PY=0,\ \mathop{\mathrm{tr}}Y=0\},\quad
q_-=\dim L(B_-).
```
On paper, $\dim B_-=595+n_+$. Indeed $P$ on the 1485 positive forms has rank $1484-n_+$, including the 98 vertex potentials in its range. To see the latter, project $`E\,\mathop{\mathrm{diag}}(b)\,E`$ onto opposite signs. On a nonedge $ij$ with opposite $uv$ the difference between the two entries of this form, multiplied by $49$, is
```math
 -\frac{19}{11}(b_i+b_j-b_u-b_v)
 -\frac{2}{11}((Ab)_i+(Ab)_j-(Ab)_u-(Ab)_v).
```
Here the coefficient includes the two common neighbors of a diagonal. The operator $19I+2A$ is invertible. Therefore every opposed matrix orthogonal to the projected positive forms is centered. Rank subtraction gives the count.

Now $LX=-7FXF$ on $B_-$ and the left hand side has zero entries on the diagonal and edges. Thus $q_-$ is the rank of the negative block on this subspace. The question is whether
```math
 45\le q_--n_+\le145,\qquad m=595+n_+-q_- .
```
The equality is by rank and nullity. The inequalities are targets only. Computing either dimension individually without controlling their difference would need a separate bound on the other one.

For $B_+$ use the earlier condition $FXF=0$. Let $N$ denote the block tested first, so that $B_\pm=D\cap\ker N$. The following diagnostics on the same nine graphs use successive kernels of $N,OT,NT$ on $D$. Both versions were computed modulo 1000003 and 65539, with identical dimensions. These are computations outside Lean.

| Graph | $B_-$ | $+OT$ | $+NT$ | $m$ | $B_+$ | $+OT$ | $+NT$ | $+OT^2$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| G0 | 5 | 5 | 5 | 4 | 4 | 4 | 4 | 4 |
| G1 | 4950 | 3410 | 2640 | 2640 | 7381 | 6501 | 4543 | 4543 |
| G2 | 4635 | 2312 | 1534 | 1534 | 7265 | 4858 | 1801 | 1537 |
| G3 | 4621 | 2221 | 1580 | 1580 | 7262 | 4838 | 1792 | 1581 |
| G4 | 4654 | 2405 | 1769 | 1769 | 7265 | 4858 | 2014 | 1771 |
| G5 | 4598 | 2277 | 1539 | 1536 | 7262 | 4840 | 1714 | 1542 |
| G6 | 4588 | 2163 | 1304 | 1304 | 7261 | 4831 | 1498 | 1304 |
| G7 | 4588 | 2165 | 1250 | 1250 | 7261 | 4831 | 1416 | 1250 |
| G8 | 4590 | 2164 | 1327 | 1327 | 7261 | 4831 | 1481 | 1327 |

Use `--reverse` in place of `--stream` for $B_-$ and `--modes` for $B_+$. In seven of the eight 243-vertex examples the first three tests starting with $E$ recover the full kernel. The discrepancy for G5 is three even after further powers of $T$.
