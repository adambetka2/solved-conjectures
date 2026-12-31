# Ternary labels on triangles

For [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), let $G$ have parameters $(99,14,1,2)$. Give the vertices labels in $\mathbb F_3$ such that the sum on each triangle is zero. Then at least **39 of the 231 triangles are monochromatic**. This is [Conway99.Ternary.monochromatic_bound](../../lean/Conway99/TernaryResidual.lean). It allows constant labels and arbitrary automorphism groups.

[Djematene's paper on the 243-vertex graphs](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex) motivates the label space and the use of monochromatic triangles at a vertex. The existence of a nonconstant labeling in the general family is among the questions at the end of that paper. We make no assumption that one exists here.

## Two moments

Write $A$ for the adjacency matrix. For each vertex $x$, let $d(x)$ be the number of monochromatic triangles at $x$ minus one. For each color $i$ let $u_i$ be the indicator of its color class and set
```math
v_i(x)=u_i(x)d(x),\qquad n_i=\sum_x u_i(x),\qquad
m_i=\sum_x v_i(x),\qquad h_i=\sum_x v_i(x)^2 .
```
If $w_i$ triangles have color $i$, then $m_i=3w_i-n_i$. Put $w=\sum_i w_i$.

Every triangle is monochromatic or has all three colors. On the seven triangles through a vertex, adding the two other entries of $u_i-u_j$ therefore gives
```math
(A+4I)(u_i-u_j)=3(v_i-v_j).
```
See [neighbor_difference](../../lean/Conway99/TernaryLines.lean). Summing, and separately applying $A-3I$ and using $A^2+A-12I=2J$, gives
```math
m_i-m_j=6(n_i-n_j),\qquad
3(A-3I)(v_i-v_j)=2(n_i-n_j)\mathbf1.
```
Pair the second identity with $u_i-u_j$ and move $A$ to the other factor. For distinct $i,j$ this gives
```math
9(h_i+h_j)=21(m_i+m_j)+2(n_i-n_j)^2.
```
Combining the three pairs, if $i,j,k$ are distinct then
```math
9h_i=21m_i+2(n_i-n_j)(n_i-n_k).
```
The identities are [first_moment, residual_difference, pair_moment and second_moment](../../lean/Conway99/TernaryMoments.lean).

## Fewer than 39

Suppose $w\le38$, so $\sum m_i=3w-99\le15$. If $n_i=33-a$ with $a\ge1$, the first moment and $-n_i\le m_i$ give
```math
a-33\le m_i\le5-6a,\qquad 1\le a\le5 .
```
The two differences $n_i-n_j,n_i-n_k$ sum to $-3a$. Thus $9h_i\le105-126a+9a^2/2<0$. This forces all three sizes to equal 33. The $m_i$ have a common value $m\le5$, and $3h_i=7m$. Integrality leaves $m=0$ or $m=3$.

If $m=0$, then all $v_i$ vanish. Every vertex belongs to exactly one monochromatic triangle. Any adjacent vertices of the same color have a third vertex of that color completing the triangle. Thus each class induces eleven separate triangles, contradicting the [packing bound](triangle_packing.md). See [no_flat](../../lean/Conway99/ColorPacking.lean).

## The case of 36 triangles

Here $m=3$ and $h_i=7$. The vector $z=(A-3I)v_i$ is independent of $i$. The positive entries of each $v_i$ sum to at most 5 and the negative entries sum to at least $-2$, since $\sum |v_i|\le h_i$. At a vertex of color $i$ with $d(x)>0$,
```math
-2\le z(x)=(Av_i)(x)-3d(x)\le 5-4d(x).
```
The lower bound uses any second color. Hence $d$ only takes the values $-1,0,1$. Each class has five positive vertices and two negative vertices. A negative vertex has no neighbor of its own color, so $z(x)=3$ there.

Put $p_i=\langle v_i,z\rangle$. Squaring $A-3I$ gives $`\|z\|^2=18-7p_i`$, so these values have a common value $p$. Also $\sum z=33$. At every vertex
```math
z(x)^2-z(x)+2z(x)d(x)\ge0.
```
For $d=0,1$ this follows from integrality and for $d=-1$ from $z=3$. Summing gives $0\le18-7p-33+6p$, or $p\le-15$.

Fix $j\ne i$ and write $k(x)$ for the number of neighbors of $x$ among the two negative vertices of color $j$. They have at most two common neighbors, so $\sum_x \binom{k(x)}2\le2$. At each positive vertex of color $i$, we have $z(x)=(Av_j)(x)\ge-k(x)\ge-1-\binom{k(x)}2$. The five positive and two negative vertices of color $i$ now give $p\ge-5-2-6=-13$. This contradiction proves the bound. See [pairing_lower and pairing_upper](../../lean/Conway99/TernaryResidual.lean).

## Checks and scope

The standard constant label satisfies all the equations and has $w=231$. The bound neither supplies a labeling near the lower endpoint nor settles graph existence.

```sh
lake build +Conway99.TernaryResidual
lake env lean --stdin <<'LEAN'
import Conway99.TernaryResidual
#print axioms Conway99.Ternary.first_moment
#print axioms Conway99.Ternary.second_moment
#print axioms Conway99.Ternary.balanced_moments
#print axioms Conway99.Ternary.monochromatic_bound
LEAN
lake env leanexport Conway99.TernaryResidual -- \
  Conway99.Ternary.first_moment \
  Conway99.Ternary.second_moment \
  Conway99.Ternary.balanced_moments \
  Conway99.Ternary.monochromatic_bound > ternary_labels.export
lake env leanchecker-paranoid --from-export ternary_labels.export
```

All four declarations reported only propext, Classical.choice and Quot.sound. The default kernel accepted the joint export. A fresh reader checked the statements and definitions against the source question and the recorded target without seeing the proofs.
