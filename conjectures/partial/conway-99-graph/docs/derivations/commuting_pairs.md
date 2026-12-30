# Commuting pairs

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](root_compression.md) · [Next](binary_tests.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Comparing the two spaces on the same columns

Fix any vertex $x$, and use $N,O,R,P,C,H$ as in [(7)](triangle_vanishing.md#completing-the-mixed-matrix). In particular $C$ denotes adjacency on $O$, and $R$ denotes label-to-site incidence. Compare the mixed space $M$ with the [centered commuting space](restricted_periods.md#removing-columns-of-periods) $C_0$. We have
$$
 \dim C_0=m+66
$$
by [dual_square_identity](../../lean/Conway99/BalancedMargins.lean). Indeed each commuting matrix sends the constant vector into its span by the simplicity of the top eigenvalue, and $J-I-A$ realizes a nonzero constant output.

For any far symmetric matrix (zero diagonal and edges), let $\sigma$ exchange the diagonals on each square. Write $D_*=I+2A$ and put
$$
 \mathcal W_x=\{W=W^t\text{ far and centered, supported on }O\times O:
      D_* W D_*=49\sigma W\},\qquad w_x=\dim\mathcal W_x .
$$
**Theorem on paper.** At every root,
$$
 \boxed{2m\le1011+w_x.} \tag{W1}
$$
In particular $w_x\le90$ at one root suffices to prove $m\le550$. If $m\ge551$, then $w_x\ge91$ at every root. Even requiring a further zero column at any one site leaves at least 21 dimensions. The number 91 counts pairs of matrices, allowing one member of a pair to vanish.

**Proof.** Consider pairs $(X,B)\in M\oplus C_0$ with $Xe_x=B e_x=0$. This costs at most $2\cdot83$. Their principal blocks on $N[x]$ vanish by the two square rules. Also $X A e_x=B A e_x=0$. Thus the difference of the $O,N$ blocks belongs to the space
$$
 D_{p,a}=0\quad(a\in p),\qquad D\mathbf1=0,\qquad D^t\mathbf1=0.
$$
Its dimension is $14\cdot72-84-14+1=911$. The 1008 positions are the edges of a connected bipartite graph, since any two labels have a common incident site in this graph and every site has twelve incident labels. Thus the vanishing sums have just the one dependence.

Require the two blocks to agree. On centered matrices conjugation $W\mapsto D_* W D_*/49$ acts by $+1$ on the two pure blocks and $-1$ on the mixed block. This follows from the values $7,-7$ on $E,F$. The map
$$
 (X,B)\longmapsto W=B-X,\qquad
 X=(\sigma W-W)/2,\quad B=(\sigma W+W)/2
$$
identifies the resulting space with $\mathcal W_x$. For the reverse inclusion, $\sigma W$ is centered by the reflection equation, and both $W$ and $\sigma W$ have zero column at $x$. Moreover $\sigma W$ vanishes on the block on $N[x]$. The two block decompositions and the square signs now give the inverse. This proves $w_x\ge 2m+66-166-911$. A site has twelve neighbors among the 83 other sites. Its column in $W$ costs at most $71-1=70$ more. $\square$

The common $O,N$ block $Y$ has more zeros than the difference space used to count it. It vanishes on $K_{\bar a}$ in column $a$ because the two square rules have opposite signs across the matching. Also $RY=0$ since one equation makes it symmetric and the other makes it skew. Thus
$$
 Y\mathbf1=0,\qquad RY=0,\qquad
 Y_a\text{ supported on }O_a .
$$
These local conditions leave $14\cdot48-70=602$ dimensions before testing the site entries, by the [three-axis sum argument](triangle_vanishing.md#the-local-data). They do not say that the common block determines the pair.

### A binary test on 1071 squares

The whole pair **is** determined by one arbitrarily chosen entry of $W$ on each square wholly within $O$. No compatibility between the choices of diagonals is needed. Moreover a binary test on these same squares gives a sufficient criterion for the upper target.

Let $Z$ be the symmetric binary matrix given by a value on both diagonals of each such square and zeros elsewhere. There are [1071 variables](triangle_vanishing.md#remaining-equations). Put $D(Z)=AZ+ZA$ over $\mathbb F_2$. Impose the following linear conditions.
1. $Z\mathbf1=0$, and $D(Z)$ takes equal values on opposite diagonals of **all** squares.
2. $R Z_{OO} R^t=0$ and $D(Z)_{a,p}=0$ for $p\in K_{\bar a}$.
3. For each label $a$, $\sum_{p\in K_a} D(Z)_{a,p}=0$ and $\sum_{p\in O_a} D(Z)_{a,p}=0$.

Write $b_x$ for the dimension of this binary space. Then
$$
 w_x\le b_x,\qquad
 \operatorname{rank}_{\mathbb F_2}(\text{listed conditions})\ge981
 \quad\Longrightarrow\quad m\le550 . \tag{W2}
$$
One may omit redundant sums, which are displayed to describe the common block.

**Proof.** Use the saturated lattice of integral $W\in\mathcal W_x$. Reduction modulo two preserves its dimension since if $W$ is even then $W/2$ lies in the same lattice. This is the [integral reduction argument](../../lean/Conway99/PrimeReduction.lean). The reflection equation gives $W\equiv\sigma W\bmod2$. Thus the reduction $Z$ has precisely the allowed support, even though $W$ may be nonzero on pairs of sites sharing a parent. In particular vanishing on a choice of one entry per exterior square makes $W$ even. A nonzero rational solution with those zeros could be scaled to a primitive integral one, a contradiction.

Both $X,B$ from the inverse are integral. Expanding the reflection shows
$$
 49 X=-24W+AW+WA+2AWA,\qquad X\equiv D(Z)\pmod2 .
$$
This gives the first condition and the vanishing on the opposite strip. The $N,N$ block of the reflection gives $4R W_{OO} R^t=0$ over the integers. Reduction **after division** gives the other condition. The last sums follow from the support and centering of $Y$. This proves (W2).

One can instead delete any one site $p$ before the binary test. Of its 71 nonneighbors among the sites, ten share each of its two parents, giving $71-20=51$ on exterior squares. The binary problem then has $1071-51=1020$ variables. A rank of at least $1000$ in that problem suffices by the 21-dimensional conclusion in (W1). Neither binary rank bound has been established.
