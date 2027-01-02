# Factoring square traces

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek $301\le m\le400$ for the [rational square dimension](square_correspondence.md). [Brouwer](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists existence as open. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/conway-99-transport) establish connectivity of ordered edges under opposite moves. The [trace ceiling](edge_rank.md#where-this-test-stops) points to chains of three and four squares as the next counts to control. Try to express these counts as quadratic forms of the ordered-edge adjacency and test the resulting bounds on fixed examples. The intended gain is to use the extra constraints of lying on edges at intermediate steps. This note is exploratory.

## One fixed space

Write $P$ for the orthogonal projection onto symmetric matrices supported on nonedges. Let $S$ exchange opposite diagonals on this space and vanish on its orthogonal complement. Then $S^2=P$. If $P_E,P_F$ are the projections onto adjacency eigenvalues $3,-4$, put
```math
 R=P_E-P_F=\frac{2A+I}{7}-\frac{29}{693}J,\qquad
 W(X)=RXR,\qquad F=SW .
```
Here $R$ kills the constant vector. Both $S$ and $W$ are self-adjoint and satisfy $B^3=B$, so neither can increase norm. If $FX=X$, equality of norms implies $W^2X=X$, $SX=WX$ and $PX=X$. The two parts $(X-WX)/2$ and $(X+WX)/2$ lie in the mixed square space and the centered commuting space respectively. Each element of either space is fixed. Thus
```math
 d=\dim\ker(I-F)=2m+66,\qquad
 301\le m\le400 \ \Longleftrightarrow\ 668\le d<868 .
```

## Trace test of arbitrary order

Take a finite list $a_0,\dots,a_{k-1}$ of rational coefficients and put $t_0=4158$, $t_r=\mathop{\mathrm{tr}}F^r$ for $r>0$. Define
```math
 Q(a)=4158\sum_i a_i^2 +2\sum_{i<j} a_i a_j t_{j-i}.
```
Equivalently, start with the empty list, $Q=0$ and $B=0$. Adjoining $c$ at the front gives
```math
 Q'=4158c^2+2c\mathop{\mathrm{tr}}(F B)+Q,\qquad B'=cP+FB.
```
Since $PF=F$, $`\|B'\|_{\mathrm{HS}}^2=4158c^2+2c\mathop{\mathrm{tr}}(FB)+\|FB\|_{\mathrm{HS}}^2`$. The contraction inequality proves inductively
```math
 (2m+66)\Big(\sum_i a_i\Big)^2\ \le\ \|B\|_{\mathrm{HS}}^2\ \le\ Q(a).
```
The first inequality uses the action of $B$ on the fixed space. The left side is what the constant list of length $k$, normalized by $1/k$, gives in the limit. Indeed an eigenvalue of a contraction has absolute value at most one, the average of its first $k$ powers tends to zero unless it is one, and a nontrivial Jordan block at one would contradict power boundedness. The limit concerns the trace test $Q$ as well, by averaging the partial sums with the triangular weights in its formula. The finite inequalities suffice to use the method.

## Reading the longer chains on ordered edges

Let $L(X)=RX$ and $D(X)=XR$. They commute and $LD=W$. Set
```math
 U=DSD,\qquad C_n=LF^nSL.
```
With $E_{ij}$ the matrix units, $U(E_{ij})_{uv}$ is zero unless $u\sim i$. In the latter case let $e=(u,i)$ be an ordered edge. Write $b\parallel e$ when $b=(p,q)$ is a parallel opposite, so that $u,i,q,p$ is a square. Then
```math
 U(E_{ij})_{uv}=\frac12\sum_{b\parallel e}R_{j,b_1}R_{b_2,v}.
```
The order of the endpoints is significant. For example, writing a square as $i,p,j,q$, the $(ij,pq)$ entry of $S$ is $1/2$. Grouping the indices as $(ip,jq)$ therefore gives one half the adjacency of parallel moves with the second ordered edge reversed.

By cyclicity, $t_{n+2}=\mathop{\mathrm{tr}}(U C_n)$. Self-adjointness of $U$ gives
```math
 t_{n+2}=\sum_{u\sim i}\sum_{j,v} U(E_{ij})_{uv}C_n(E_{ij})_{uv}.
```
All twelve first endpoints $b_1$ are distinct, as are all twelve second endpoints. As $R^2=I-J/99$, each of the 1386 ordered edges contributes
```math
 \frac14\left(12\left(\frac{98}{99}\right)^2+132\left(\frac1{99}\right)^2\right)=\frac{3205}{1089}
```
to the squared norm of $U$. Hence with $e_n=\sum_{u\sim i}\sum_{j,v} C_n(E_{ij})_{uv}^2$,
```math
 11\,t_{n+2}^2\le44870\, e_n.
```
This distinguishes energy on pairs $u\sim i$ from the full squared norm of $C_n$. A useful bound requires controlling the former or the component along $U$ directly.

One can also write $t_k$ for $k\ge1$ as a quadratic form on lists of ordered edges. Let $H^\times_{ab}=1$ if $a$ is parallel to the reversal of $b$, and zero otherwise. For a list $a_0,\dots,a_{k-1}$ of ordered edges use cyclic indexing and put $`f(a)=\prod_i R_{(a_i)_2,(a_{i+1})_1}`$. Expanding the trace and grouping indices in the order just described yields $2^k t_k=\langle f,(H^\times)^{\otimes k} f\rangle$. This last expression is on paper. The calculations use matrix multiplication and do not form the lists.

## Fixed examples

Use [square_channels.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/square_channels.py) on the [published graphs](observation_budget.md#test-on-eight-graphs). Use `--constant 0` so $R$ kills the constant vector. The flag also permits the two orthogonal extensions acting by $+1$ and $-1$ on constants as separate diagnostics. All values here are numerical. For $n=1$, the unrestricted energy column is $`\|SWS\|^2_{\mathrm{HS}}`$ before the two multiplications by $L$. The edge energy column is $e_1$ after both multiplications. Their ratio includes any loss on constants.

| Graph | $`\|SWS\|^2_{\mathrm{HS}}`$ | $e_1$ | $t_3$ |
| --- | ---: | ---: | ---: |
| G0 | 7.778 | 3.177 | 3.506 |
| G1 | 23975.378 | 5065.575 | 3035.135 |
| G2 | 23975.378 | 4489.813 | 3671.179 |
| G3 | 23975.378 | 4561.249 | 4067.948 |
| G4 | 23975.378 | 4598.819 | 3987.055 |
| G5 | 23975.378 | 4547.741 | 4300.084 |
| G6 | 23975.378 | 4536.554 | 4167.721 |
| G7 | 23975.378 | 4538.185 | 4158.656 |
| G8 | 23975.378 | 4539.567 | 4126.831 |

As a check, diagonalizing $SW$ in translation blocks gives the same $t_3$ in G0, G1 and G7. In G1 and G7 the best $Q$ computed for lists of sum one has the following values. The last row counts eigenvalues within $10^{-7}$ of one.

| Length | G1 | G7 |
| --- | ---: | ---: |
| 4 | 9246.714 | 9134.464 |
| 8 | 6767.370 | 6527.653 |
| 12 | 6468.890 | 5574.404 |
| 16 | 6246.626 | 5043.555 |
| 32 | 5967.595 | 4096.588 |
| 256 | 5703.111 | 3025.344 |
| Fixed dimension | 5664 | 2884 |

The scaled cutoff $868/4158$ of the 26730 nonedge pairs is $5580$. G7 crosses it by length twelve. G1 cannot cross it. This comparison says nothing about the values at 99. A bound valid at the same proportion in all these graphs cannot suffice.

```sh
cd conway-99/experiments
uv run --no-project --with python-flint --with numpy --with scipy python -B square_channels.py --constant 0 0 1 2 3 4 5 6 7 8
uv run --no-project --with python-flint --with numpy --with scipy python -B square_channels.py --constant 0 --moments 256 0 1 7
```

## Verification

`lake build +Conway99.ChannelDarts` compiled [ChannelMaps](../../lean/Conway99/ChannelMaps.lean), [ChannelSpace](../../lean/Conway99/ChannelSpace.lean), [ChannelTest](../../lean/Conway99/ChannelTest.lean), [ChannelEdges](../../lean/Conway99/ChannelEdges.lean) and [ChannelDarts](../../lean/Conway99/ChannelDarts.lean). The 70 declarations checked by `#print axioms` used only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay passed `leanchecker-paranoid --from-export`. A fresh reader checked the nine principal statements against the definitions and source without seeing the proofs. In the trace expansion the coefficient is initially $\mathop{\mathrm{tr}}(F^r P)$, equal to $\mathop{\mathrm{tr}}(F^r)$ by cyclicity and $PF=F$ when $r>0$. The theorem `channel_upper` requires a list with $Q(a)<868(\sum_i a_i)^2$. No such list is established for 99 vertices.
