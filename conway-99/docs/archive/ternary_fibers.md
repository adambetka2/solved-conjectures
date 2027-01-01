# Ternary fibers and extra triples

Assume a graph $G$ with parameters $(99,14,1,2)$, as in [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf). The question of ternary labelings arises in [Djematene's paper on the 243-vertex graphs](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex). The following conclusions apply without any assumption on the automorphism group.

Let $f$ map the vertices to a finite vector space $W$ over $\mathbb F_3$, with $f(x)+f(y)+f(z)=0$ on every triangle. Let $D$ count ordered pairs with equal images. Let $T$ count ordered triples with image sum zero. Both counts allow repetitions. Then [`fiber_moment`](../../lean/Conway99/FiberAverage.lean) gives
```math
 |W|(7T+81D)\ge7585974.
```

If $f$ is injective, let $E$ count ordered triples of zero sum whose first two vertices are distinct and nonadjacent. Such a triple has three distinct vertices, since two equal images force all three to agree. Any adjacent pair determines the third image and hence the third vertex of the corresponding triangle. Thus the triples in $E$ have no graph edge. Here $D=99$ and $T=99+99\cdot14+E$. By [`extra_bound` and `five_space`](../../lean/Conway99/ExtraTriples.lean),
```math
 |W|(18414+7E)\ge7585974,\qquad
 |W|\le243\ \Longrightarrow\ E\ge1830.
```
This means at least 305 unordered triples in five dimensions in addition to the 231 triangles. An injection in which collinear triples are precisely graph triangles would need at least six dimensions. Existence of an injection or even a nonconstant scalar labeling is not part of these statements.

## Scalar fibers

For nonconstant scalar labels, [`fiber_bound`](../../lean/Conway99/FiberMoments.lean) gives at least 24 vertices of each color.

Write $n_i$ for a class size, $d_i$ for the number of monochrome triangles through a vertex minus one on class $i$, extended by zero elsewhere, $m_i=\sum d_i$, $h_i=\sum d_i^2$. The [two moments](ternary_labels.md), [divisibility](../../lean/Conway99/IsotropicLabels.lean) and [adjacency bound](../../lean/Conway99/StarWeight.lean) give
```math
3\mid n_i,\quad m_i-m_j=6(n_i-n_j),\quad
9h_i=21m_i+2(n_i-n_j)(n_i-n_k),\quad18m_i\le n_i^2+9n_i.
```
Order the sizes $a\le b\le c$ and use subscripts $A,B,C$ in that order. From $m_A\ge-a$ one gets $c(99-c)\le126a$. If $a=0$ the labeling is constant. For $0< a\le18$ one has $2a\le c\le99-2a$. Thus $2a(99-2a)\le126a$, forcing $a=b=18$, $c=63$ and $m_A=-18$. Then $9h_A=-378$, impossible.

For $a=21$ write $b=39-3u$, $c=39+3u$ with $0\le u\le6$. Let $r$ count the monochrome triangles of class $A$. Then
```math
\begin{aligned}
m_A&=3r-21, &h_A&=7r+23-2u^2,\\
m_C&=3r+87+18u, &h_C&=7r+203+66u+4u^2.
\end{aligned}
```
Sum $(d_i-j)(d_i-j-1)\ge0$ on class $i$ with $j=-1$ for $A$ and $j=2,3$ for $C$. This gives
```math
 u^2\le5r+1,\quad 8r\le2-6u+4u^2,\quad14r\le62-24u+4u^2.
```
The first and third inequalities yield $u^2-20u+54\ge0$, hence $u\le3$. Now $u^2\le3u$ in the last two bounds gives $8r\le2+6u$ and $14r\le62-12u$. If $r\ge2$ they give $u\ge3$ and $u\le2$. Thus $r\le1$, so $u\le2$ and $8r\le2+2u$ gives $r=0$.

Now $d_A=-1$ on $A$, whence $h_A=21$ and $u=1$. On $C$ equality holds for $j=2$, so $d_C\ge2$ there. A vertex of $B$ has the same number $t$ of neighbors in $A$ and in $C$. At that vertex the [residual difference](../../lean/Conway99/TernaryMoments.lean) gives $14=\sum_{y\sim x}(d_C(y)-d_A(y))\ge3t$, so $t\le4$. The 36 vertices supply at most 144 contacts with the smallest class, which needs $7\cdot21=147$.

## Averaging the scalar inequality

For a scalar projection of $f$ write $P=3D-99^2$ and $Q=3T-99^3$ for its centered counts. A zero sum of three colors means all equal or all distinct. Thus, for sizes $33+3a,33+3b,33+3d$ with $a+b+d=0$, [`scalar_fiber`](../../lean/Conway99/ScalarFibers.lean) uses
```math
 7Q+81P=729\left(7abd+3(a^2+b^2+d^2)\right)\ge0.
```
For a constant projection the left side is $15171948$. Otherwise $a,b,d\ge-3$ are integers. Only one negative and two positive terms need attention. Write $a=-s$, $s=b+d$. Four times the expression in parentheses is
```math
 (18-7s)s^2+(6+7s)(d-b)^2.
```
It is nonnegative for $s\le2$. At $s=3$ the odd difference has square at least one.

Sum over every linear form on $W$. Every nonzero vector vanishes on exactly a third of the forms. Hence the sums of $P,Q$ are $2|W|D,2|W|T$ for the original map. The zero form alone contributes $15171948$ to the sum of $7Q+81P$.

## Verification

```sh
lake build +Conway99.ExtraTriples
lake env lean --stdin <<'LEAN'
import Conway99.ExtraTriples
#print axioms Conway99.Ternary.fiber_bound
#print axioms Conway99.Ternary.fiber_moment
#print axioms Conway99.Ternary.extra_bound
#print axioms Conway99.Ternary.five_space
LEAN
lake env leanexport Conway99.ExtraTriples -- \
  Conway99.Ternary.fiber_bound \
  Conway99.Ternary.fiber_moment \
  Conway99.Ternary.extra_bound \
  Conway99.Ternary.five_space > /tmp/ternary_fibers.export
lake env leanchecker-paranoid --from-export /tmp/ternary_fibers.export
```

The four roots reported only `propext`, `Classical.choice` and `Quot.sound`. The kernel accepted the joint export. An independent reader checked the statements and definitions without reading their proofs.
