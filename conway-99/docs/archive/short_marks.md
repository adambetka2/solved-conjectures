# Short integer eigenvectors

The target remains [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) in its [Mathlib formulation](../../lean/Conway99/MathlibStatement.lean). Assume a finite simple graph with parameters $(99,14,1,2)$. Write $A$ for adjacency and $\mathbf1$ for the constant vector. Define
```math
d_i=Ae_i-3e_i,\qquad v_i=\mathbf1-9d_i.
```
The graph gives 99 vectors $v_i$ of squared length $1764$, with $Av_i=-4v_i$. These are the rows of the Gram matrix of [the marks studied by Yongxian Zhang](https://raw.githubusercontent.com/mxym/math/main/research/conway-99/marked-coset-shells/README.md). Here the comparison takes place in the integer coordinate space. It requires no choice of lattice extension or rank.

## Statements

Let $f$ have integer entries, $Af=-4f$, and let all entries be congruent modulo nine. The following results in `Conway99.Shift` concern these vectors and the [charge equation](../../lean/Conway99/ShiftedFields.lean)
```math
Ag=2a\mathbf1-4g,\qquad m=\sum_i g_i^2.
```
Say that $g$ has sides $P,N$ when $P,N$ are disjoint and $g=\mathbf1_P-\mathbf1_N$. For vertex sets $S,T$ write $e(S,T)=\sum_{x\in S}|N(x)\cap T|$, so $e(S,S)$ counts each edge twice.

[**below_marks**](../../lean/Conway99/ShortMarks.lean) assumes the common residue is nonzero and $\sum f_i^2<1764$. Up to a global sign, $f=a\mathbf1-9g$ where $g$ satisfies the charge equation and has sides as follows.

| $a$ | $\lvert P\rvert$ | $\lvert N\rvert$ | Necessary condition |
| --- | --- | --- | --- |
| 1 | 16 | 5 | $P$ is independent and $N$ contains exactly one edge |
| 2 | 22 | 0 | $P$ is independent |
| 2 | 24 | 2 | $N$ is independent |

[**at_marks**](../../lean/Conway99/ShortMarks.lean) assumes $\sum f_i^2=1764$. Up to a global sign, $f=\mathbf1-9g$ with $g$ of charge one. Either $g$ has sides of sizes 17 and 6 respectively, with at most one edge in the negative side, or $g-d_i$ has charge zero and is zero or has squared length 14 for some $i$.

[**short_neutral** and **one_floor**](../../lean/Conway99/NeutralLength.lean) give $m\ge14$ for a nonzero charge-zero vector of squared length below 26, with every coordinate in $[-1,1]$, and $m\ge21$ for every charge-one vector. [**short_two**](../../lean/Conway99/SecondShift.lean) gives $m\ne24$ and coordinates in $[-1,1]$ for every charge-two vector with $m<32$.

[**Sides.contact_limit**](../../lean/Conway99/NegativeSites.lean) applies to any charge-two vector with sides. At $x\in N$ put $Q=N(x)\setminus P$, $d=|N(x)\cap N|$, $n=|N|$. Then
```math
3e(Q,Q)+d(13-d)+2e(N\setminus\{x\},Q)\le 10+2n.
```
In particular [**Sides.matching** and **Sides.third_pos**](../../lean/Conway99/NegativeSites.lean) give maximum degree at most one in $N$ when $n\le5$. When $n\le4$ the third point of every edge in $N$ lies in $P$.

## How the restrictions arise

Summation gives $\sum g_i=11a$. For each $x$, round the contributions to $m$ by $-g_i$ on neighbors and $g_i$ elsewhere, retaining the square at $x$. This gives
```math
m\ge7a+8g_x+g_x^2-g_x.
```
Subtracting $d_i$ lowers the charge by one and changes $m$ by $23-4a+14g_i$. These [identities](../../lean/Conway99/ShiftedFields.lean) let bounds for one charge control other charges.

For a vector with sides, count ordered pairs of distinct negative sites with common center in $P$. The number of negative neighbors of $i\in P$ is $4-2a+|N(i)\cap P|$. Since $k^2\ge k$ for integral $k$, the [pair estimate](../../lean/Conway99/SignMoments.lean) gives
```math
(4-2a)(3-2a)|P|+2(4-2a)e(P,P)+e(N,N)\le 2n(n-1).
```
For charge zero, the rounding inequality and its sign reversal force coordinates in $[-1,1]$ if $m<14$. The pair estimate would then give at least seven sites on each side for a nonzero vector. For charge one with $m<23$, the upper bound on entries is one. An entry at most $-2$ would give a charge-zero vector below 14 on subtracting $d_i$. Equality to $d_i$ itself costs 23. Thus $g$ has sides and the pair estimate forces $m\ge21$. Counting the same cross edges from both sides gives the edge restrictions in [FirstShift](../../lean/Conway99/FirstShift.lean). Compare [Zhang's positive sextet and pentad](https://raw.githubusercontent.com/mxym/math/main/research/conway-99/progress/2026-12-21-123-positive-sextet-and-121-pentad.md), which uses the opposite sign convention. Shifting once more gives the coordinate bounds for $a=0, m<26$ and $a=2, m<32$.

For charge two the case $m=24$ would have 23 positive sites and one negative site $x$. It sees eight positives. Take a zero neighbor $y$. It sees five positives. Each positive sees as many positives as negatives. If any positive neighbor of $y$ saw $x$, it would also see another positive, which in turn must see $x$. The edge from $x$ to the first positive would have two common neighbors. Thus every positive at $y$ is isolated among positives. The external neighborhoods of $x$ and $y$ outside their triangle have a perfect matching across them. Eight plus five exceeds twelve, forcing a matched positive pair. This is the [matching argument](../../lean/Conway99/ZeroNeighbors.lean). With exactly two negative sites joined by an edge, no positive neighbor of its third point could see either endpoint. The third point cannot itself be positive, since it would need a positive neighbor that sees a negative. If it is zero, the same matching argument applies.

For the general inequality put $U=N(x)\cap P$ and $R=P\setminus U$. Let $u=|U|=8+d$ and $q=|Q|=6-d$. Each vertex of $R$ sees two points of $U\cup Q$. The [count of ordered pairs in](../../lean/Conway99/NeighborPairs.lean) $`Q`$, removing the common center $x$, gives
```math
2|R|+e(Q,Q)\le q(q-1)+2(e(U,P)-e(U,U)).
```
The neighborhood of $x$ is a matching, so $e(U,U)-e(Q,Q)=u-q$. The charge equation on $U$ gives $e(U,P)=e(U,N)$. Summing the common-neighbor counts between $x$ and the negative sites gives $`e(U,N)+e(N\setminus\{x\},Q)+q=12+2n-d`$. Substitution gives the stated bound.

Finally, choose the common residue of $f$ up to sign in $[1,4]$ and write $f=a\mathbf1-9g$ after the sign choice. Then $\sum f_i^2=81m-99a^2\ge99a(9-a)$, leaving $a\le2$ at or below 1764. Equality to 1764 rules out common residue zero by divisibility and forces $a=1$. The argument puts necessary restrictions on the integer fields. It does not force any of the shorter nonzero residues to occur.

## Verification

```sh
lake build +Conway99.ShortMarks
lake env lean --stdin <<'LEAN'
import Conway99.ShortMarks
#print axioms Conway99.Shift.short_neutral
#print axioms Conway99.Shift.one_floor
#print axioms Conway99.Shift.short_two
#print axioms Conway99.Shift.Sides.contact_limit
#print axioms Conway99.Shift.Sides.matching
#print axioms Conway99.Shift.Sides.third_pos
#print axioms Conway99.Shift.below_marks
#print axioms Conway99.Shift.at_marks
LEAN
lake env leanexport Conway99.ShortMarks -- \
  Conway99.Shift.short_neutral \
  Conway99.Shift.one_floor \
  Conway99.Shift.short_two \
  Conway99.Shift.Sides.contact_limit \
  Conway99.Shift.Sides.matching \
  Conway99.Shift.Sides.third_pos \
  Conway99.Shift.below_marks \
  Conway99.Shift.at_marks > short_marks.export
lake env leanchecker-paranoid --from-export short_marks.export
```

The eight declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The default kernel accepted the joint export. A fresh reader checked the statements and definitions against the source question and the recorded statements without seeing the proofs.
