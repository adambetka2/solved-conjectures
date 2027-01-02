# Three independent columns

## Question and status

30 December 2026. Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the case as open. Can we force incompatible dimensions by changing only the third of three independent columns? The idea is to keep the space being measured fixed while varying the number of triangle rotations known to vanish. This extends the [column calculation](archive/column_extension.md) and [exterior rotation count](archive/edge_windows.md). It uses neither of the [trace estimates](rank_barrier.md).

**Unchecked paper argument.** The count below produces a gap of at least four in the numbers of exterior rotations for the same pair. It does not improve the unconditional interval for $m$. The extension and uniqueness estimates needed to use the gap remain open.

## Choosing the columns

Let $x,y$ be nonadjacent. Write $H$ for the graph on the 71 vertices outside both closed neighborhoods. The common neighbors $a,b$ of $x,y$ are nonadjacent. Each has ten neighbors in $H$. Indeed, among its fourteen neighbors discard $x,y$ and their two mates in the local matching. These two sets of ten are disjoint since $a,b$ already have two common neighbors. Call their union $C$ and the remaining 51 vertices $U$. A third vertex $v$ gives an independent triple with a common neighbor exactly when $v\in C$.

For $v\in H$ write $e_v$ for the number of triangles outside the three closed neighborhoods of $x,y,v$. Then **one can choose a single pair** $x,y$ and vertices $c\in C$, $u\in U$ with
```math
e_c\le49,\qquad e_u\ge53.
```

### A bound for each pair

There are 85 triangles in $H$ by [near_faces_gram](../lean/Conway99/WindowFaces.lean), since $231-2\cdot91+36=85$. Each $v$ has two neighbors in each of $N(x),N(y)$ with one overlap on $C$ and none on $U$. Thus $d_H(v)=10+1_C(v)$. If $t_v$ is the number of triangles of $H$ through $v$, then $t_v\ge4$ on $C$ since deleting three neighbors destroys at most three of its seven triangles.

A triangle $T$ of $H$ has $\sum_{v\in T}d_H(v)-6$ distinct neighbors outside $T$ in $H$. No outside vertex sees two vertices of a triangle. Thus exactly $44-|T\cap C|$ vertices of $H$ can have $T$ as an exterior triangle. Consequently
```math
\sum_{v\in H} e_v=85\cdot44-\sum_{v\in C}t_v\le3660.
```

### Averaging only the triples without a common neighbor

Fix a triangle $T$ in the full graph. The three groups of twelve neighbors outside $T$ form its wings. Each wing has a matching, and each two wings are joined by a perfect matching by the two common neighbor rule. Let $j$ count triangles across the wings. The remaining set $D$ has 60 vertices. Each has two neighbors in each wing and eight in $D$.

Of the 36 edges between wings, $36-3j$ complete triangles at a vertex of $D$. Indeed the third vertex cannot be in either endpoint's wing by the matching property. At a vertex of $D$ the six neighbors in the wings occupy six local pairs minus the number of pairs entirely in the wings. Thus the number of local pairs entirely in $D$ is one plus that same number. Summing gives $96-3j$ incidences of vertices with triangles in $D$, hence $32-j$ triangles.

The number of independent triples in $D$ is
```math
\binom{60}3-240\cdot58+60\binom82-(32-j)=21948+j.
```
To count those with a common neighbor, observe that three independent vertices have at most one common neighbor. For a center with $d$ neighbors in $D$ and $t$ matched pairs among them, the count is $\binom d3-t(d-2)$.

* Centers in $T$ contribute zero.
* Each wing center has ten neighbors in $D$. It has four matched pairs there, or five if it belongs to a triangle across wings. The two neighbors in the other wings are paired exactly in the latter case. The total contribution is $36\binom{10}3-8(144+3j)$.
* Centers in $D$ contribute $60\binom83-6(96-3j)$.

This totals $5952-6j$. Subtraction leaves $15996+7j$ independent triples without a common neighbor, exterior to $T$.

Now sum over all 231 triangles. Each triple can designate any of its three pairs as the initial pair. There are 4158 unordered nonedges. Hence the average over pairs of $\sum_{v\in U}e_v$ is at least
```math
\frac{3\cdot231\cdot15996}{4158}=2666.
```
Choose a pair reaching this average or better. Since $51\cdot52=2652$, some $e_u\ge53$. For that same pair $\sum_{v\in C}e_v\le3660-2666=994<20\cdot50$, so some $e_c\le49$.

## The two estimates that would cross

Work over the rationals. Let $M$ be the [square space](archive/square_correspondence.md) and $V$ the subspace with columns $x,y$ zero. The [column law](../lean/Conway99/ColumnExtension.lean) gives 164 admissible coordinates at the pair and 243 at the triple. With the pair fixed to zero, the third column has 82 available entries and three equations. These are zero sum and zero sum over the neighbors of $x$ and of $y$ separately. They are independent since there are available sites exclusive to each neighborhood and sites in neither. Each site is on a different square through the third vertex, and neither of the two fixed vertices lies on any of those squares. Thus the space $B_v$ of allowed third columns has dimension 79.

Let $F_v:V\to B_v$ read column $v$. Define
```math
d_v=\dim(B_v/F_vV),\qquad
h_v=\dim(\ker F_v/R_v),
```
where $R_v$ is spanned by the $e_v$ exterior triangle rotations. A rotation $[A,W_T]$ vanishes on a column if the vertex and its neighbors miss $T$. [Independence of rotations](../lean/Conway99/SquareSplit.lean) gives $\dim R_v=e_v$. Additional invisible rotations count toward $h_v$.

Rank-nullity now gives
```math
132-d_u\le79+e_u-d_u\le\dim V\le79+e_c+h_c\le128+h_c.
```
If the pair readings have deficiency $d=164-\dim(M/V)$, the same statement is
```math
296-d-d_u\le m\le292-d+h_c.
```
**The pair deficiency cancels.** In particular $h_c+d_u\ge4$ is necessary. A sufficient crossing target is $h_c+d_u\le3$. One possible allocation is $h_c\le1$ and $d_u\le2$. Neither bound is established. The exact identity is $h_c+d_u=e_u-e_c+h_u+d_c$, so simply rearranging the dimension counts cannot yield either estimate.

## How to test the missing estimates separately

Use the basis of signed square impulses, one symmetric matrix per square with opposite diagonal values. Let $L(X)=AX+XA+X$. For each $v$, let $I_v$ be the span of impulses on squares avoiding $x,y,v$. Let $J_v$ put a prescribed column from $B_v$ on its unique incident squares, with all other squares zero.

* For uniqueness at $c$, the missing space is exactly $\ker(L|_{I_c})/R_c$. One can set the inner products against the exterior rotations to zero to choose unique representatives. To prove $h_c\le1$ it would suffice to find one further scalar reading that determines such a representative. A natural place to begin is the neighborhood of the common neighbor of $x,y,c$, where the three prescribed zero columns force three rows of the neighborhood block to vanish.
* For extension at $u$, the defect is exactly the image dimension of $B_u\to\mathop{\mathrm{Sym}}\nolimits_{99}(\mathbb Q)/L(I_u)$ given by $b\mapsto[L(J_ub)]$. Equivalently test symmetric $Y$ for which $L(Y)$ has equal diagonal-pair values on every square avoiding $x,y,u$. Self-adjointness of $L$ gives all obstructions as $b\mapsto\langle L(Y),J_ub\rangle$. It suffices to show these functionals span at most two dimensions on $B_u$. The six distinct pairwise common neighbors of $x,y,u$ make this a different local problem from the one at $c$.

The open issue is how to propagate those local conditions. Counting the 79 coordinates as extendible or treating every invisible solution as an exterior rotation would assume the very claims needed for the contradiction.
