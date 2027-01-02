# Fourth contact moment

29 December 2026. Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. The [literature comparison](../literature_status.md#before-starting-work) and the [cubic bound](square_correspondence.md#three-contact-steps) leave the intervals compatible. An upper bound of $42+\kappa$ on $b$ would settle nonexistence even for a graph with trivial automorphism group.

## Proposed estimate

For every finite simple graph $G$ satisfying Mathlib's $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, work on rational matrices. Retain the definitions of $A,L,P,T,U,H$ from [square correspondences](square_correspondence.md). Let $J$ have all entries one, and $d$ have entries one at $xy,yx$ and negative one at $uv,vu$ on a circuit $x,u,y,v$. Consider
```math
 W=L(d)-2T(d),\qquad R=L(Td)-dJ-Jd.
```
The first target is the exact relation
```math
 \|R\|_F^2+\tfrac14\|AW-WA\|_F^2=49\|Td\|_F^2.
```
The next target is to use the entries of $W$ on the four neighborhoods to prove
```math
 \mathop{\mathrm{tr}} U^4\le49\mathop{\mathrm{tr}} U^2-\frac{2079}{4}\cdot240.
```
A trace estimate with $U^2+tU$ could then improve the lower bound of 505 on the rank of $U$. The term $(I-P)R$ measures the part on equal diagonals and on the diagonal and edges. Estimating these separately makes it possible to strengthen the test. The method uses local identities and sums over all squares, with no case search.

## Splitting the norm

The [calculation](../../lean/Conway99/FourthEnergy.lean) works in the full matrix space. Write $s=d\mathbf1$, $t=(Td)\mathbf1$. The [vertex action](../../lean/Conway99/ImpulseLoad.lean) gives $t=Hs$ with $`\|s\|^2=4`$, $s^tAs=-8$, $s^tt=32$ and $`\|t\|^2=266`$.

Let $M=2A+I$ so $M^2=49I+8J$. Since $[A,L(d)]=2[J,d]$, the symmetric and skew parts of $(Td)M-2dJ$ are $R$ and $[A,W]/2$. The squared norm is
```math
 49\|Td\|_F^2+8\|t\|^2-116s^tt+396\|s\|^2=49\|Td\|_F^2 .
```
This gives the first identity. Define $\mathcal B(X,Y)=\mathop{\mathrm{tr}}(X A Y(A+I))$. The [reflection](../../lean/Conway99/ReflectedShift.lean) $W=(I-2P)L(d)$ has squared norm $100$ since $L^2(d)$ has value $25$ on the first diagonal and $-25$ on the other. Also $W\mathbf1=s+2As$ has squared norm $196$. Thus
```math
 \tfrac14\|[A,W]\|_F^2=
 \tfrac12\big(12\|W\|_F^2+2\|W\mathbf1\|^2-\mathcal B(W,W)\big)
 =796-\mathcal B(W,W)/2 .
```

Write $V_0=T-U$. By the [vertex projection](../../lean/Conway99/DefectProjection.lean),
```math
 PR=U^2d+\tfrac32 V_0 d,\qquad U V_0=V_0 U=0 .
```
Indeed $P(dJ+Jd)=-Bs/2$ and $T^2d=U^2d+B H(A-11I)^{-1}s$, where $B$ denotes the potential. On the diagonal and edges the entries of $R$ are $-s_i-s_j$. The sum of their squares equals $`32\|s\|^2+2s^tAs=112`$. Hence $`\|(I-P)R\|_F^2\ge112`$.

## Overlap of neighborhoods

Let $\Lambda_{xy}$ denote the adjacency matrix supported in $N(x)$, putting an edge $ij$ there when $x,i,z,j$ form a square for some neighbor $z$ of $y$. For an ordered nonedge $x,y$ this is a [single change of diagonal](../../lean/Conway99/LinkSites.lean) in the earlier cubic calculation. We have
```math
 W=\Lambda_{xy}+\Lambda_{yx}-\Lambda_{uv}-\Lambda_{vu}-d.
```
The [degree](../../lean/Conway99/LinkDegrees.lean) $r_i$ at $i\in N(x)$ counts common neighbors of $i,y$ outside $N[x]$. The two common neighbors of $x,y$ and their mates in $N(x)$ have degree one. The total degree is $24$ and every degree is at most two, giving $\sum r_i^2\le44$.

For $X=\Lambda_{xy}$ and $Y=\Lambda_{ab}$, the quadratic term in $\mathcal B(X,Y)$ is the [sum of products](../../lean/Conway99/LinkOverlap.lean) $`(XA)_{ij}(YA)_{ji}`$ over $i\in N(x), j\in N(a)$. Bound the products by the mean of the squares.

* If $Y=X$, multiplication by the restriction of $A$ to $N(x)$ permutes columns. The quadratic term is at most $24$. The other term is at most $\sum r_i(r_i-1)\le20$.
* For $Y=\Lambda_{yx}$, the row at $i$ has sum of squares over $N(y)$ at most $r_i^2+r_i$. In expanding the square each repeated index contributes at most two, and each ordered pair of distinct indices contributes at most one since $x$ is already a common neighbor outside $N(y)$. The quadratic term is at most $68$. In the other term only the two common neighbors of $x,y$ occur, each contributing at most one.

This gives the [upper bounds](../../lean/Conway99/LinkBounds.lean) $44$ and $70$. For $Y=\Lambda_{uv}$, the [lower bound](../../lean/Conway99/LinkIncidence.lean) is $4$. Indeed let $a$ be the unique partner of $u$ in $X$. Then $a,u$ are nonadjacent. Each of their two common neighbors has positive degree in $Y$. Thus $(AYA)_{au}\ge2$, and the reversed entry gives the same contribution.

Finally $\mathcal B(d,X)\ge2$. The terms with a positive sign give at least four, since $(AXA)_{yx}=2$. The negative terms cost at most one each since the common neighbor of $x,u$ has degree one in $X$, and likewise for $x,v$. By [direct evaluation](../../lean/Conway99/LinkImpulse.lean), $\mathcal B(d,d)=-8$. The form is symmetric on symmetric matrices. Rotating the square therefore gives
```math
 \mathcal B(X,W)\le 44+70-4-4-2=104,\quad \mathcal B(d,W)\ge16,\quad
 \mathcal B(W,W)\le4\cdot104-16=400.
```

## Rank

For each impulse the quantity
```math
 \ell(d)=\|(I-P)R\|_F^2+657/2-\mathcal B(W,W)/2
```
is at least $481/2$. The identities above give
```math
 \ell(d)=\tfrac{187}4\|Td\|_F^2+\tfrac94\|Ud\|_F^2-\|U^2d\|_F^2-935/2 .
```
The $2079$ matrices $d/2$ form an orthonormal basis of the opposite-sign space, taking one orientation per square. Summing and using $\mathop{\mathrm{tr}}T^2-\mathop{\mathrm{tr}}U^2=10395/2$ gives the [fourth trace bound](../../lean/Conway99/FourthTrace.lean)
```math
 \mathop{\mathrm{tr}}U^4\le49\mathop{\mathrm{tr}}U^2-\tfrac{2079}4\cdot\tfrac{481}2 .
```
For each rational $a$ with $4a\ge209$, take the trace of $(2U^2+U-aI)^2$ on the image of $U$. The [rank test](../../lean/Conway99/FourthRank.lean) combines this nonnegative trace with the first three moments. For every common lower bound $z$ on $\ell(d)$ it gives
```math
 a^2\mathop{\mathrm{rank}}U\ge2772a+(4a-209)\tfrac{43659}2+64449+2079z .
```
Using $a=88$ and $z=481/2$ yields [rank at least 508](../../lean/Conway99/ReflectedOverlap.lean). Consequently $b\le878+\kappa\le890$ and $m\le1121$. These bounds remain compatible with existence.

## Verification

Run `lake build +Conway99.ReflectedOverlap +Conway99.Audit` for the targeted build and axiom lists. Ten statements from this calculation passed an independent blind statement review. Their kernel replay together with the preceding 60 statements succeeded. Their axiom lists contain only the standard axioms.

## Scope of the test

The next question is whether increasing $z$ alone in this particular rank test could certify a two-digit upper bound. Under the same unrestricted hypothesis the proposed ceiling on its right side is $1258a^2$. The approach is to bound $49\mathop{\mathrm{tr}}U^2-\mathop{\mathrm{tr}}U^4$ in the other direction using $(2U^2-49I)^2$ on the image, then use $b\ge43+\kappa$.

The [ceiling](../../lean/Conway99/MomentCeiling.lean) follows by taking that trace. For $r=\mathop{\mathrm{rank}} U$,
```math
 2079z\le196\mathop{\mathrm{tr}} U^2-4\mathop{\mathrm{tr}} U^4
 \le2401r\le2401\cdot1343 .
```
Substituting in the rank test gives
```math
 2772a+(4a-209)\tfrac{43659}2+64449+2079z < 1258a^2
```
throughout $4a\ge209$. Thus the integer lower bound obtained from this inequality can be at most $1258$. The equality $b-\kappa=1386-r$ would then give at best $b-\kappa\le128$. The actual rank can exceed $1258$. This limitation applies to this test with its stated inputs.

All three additional statements passed a blind statement review and the joint kernel replay of 73 statements. Their axiom lists contained only the standard axioms.

## Testing the current limits

Keep the same graph hypotheses and rank test. A sharper ceiling should follow by bounding the second moment above, counting the link contributions at the two common neighbors of a nonedge, then combining the result with [the lower bound of 45](triangle_energy.md) on $b-\kappa$. For the separate [double move](diagonal_moves.md) test the question is how much a sharper second moment alone could buy.

For each link $\Lambda_{xy}$ the two common neighbors of $x,y$ have link degree one and are unlinked to each other. Thus $\langle Ld,\Lambda_{xy}\rangle\ge-4$. Rotating gives $\langle Ld,Ld-2Td\rangle\ge-20$ since $\langle Ld,d\rangle=4$. Consequently [contact_energy_limit and contact_moment_limit](../../lean/Conway99/ContactWindow.lean) give
```math
 \|Td\|^2\le60,\qquad 43659/2\le u=\mathop{\mathrm{tr}}U^2\le51975/2.
```
Write $r=\mathop{\mathrm{rank}}U$. Taking the trace of $(2U^2-38I)^2$ on the range yields
```math
 2079z\le 196u-4\mathop{\mathrm{tr}}U^4\le44u+1444r\le3079854,
 \qquad r\le1341.
```
The [coefficient tests](../../lean/Conway99/RankLimits.lean) concern the expression
```math
 N(t,c,x,z)=2772ct+(4t-c^2-12c-196)x+64449c+2079z .
```
For $c\ge0$, tracing $(2U^2+cU-tI)^2$ gives $N(t,c,u,z)\le t^2 r$. All the following limits hold for every uniform lower bound $z$ on the local loss.

* If $4t\ge209$, then $N(t,1,43659/2,z)<1205t^2$.
* For every $t$, even with the actual second moment, $N(t,1,u,z)<1245t^2$.
* If $c\ge0$ and $4t\ge c^2+12c+196$, then $N(t,c,u,z)<1283t^2$.

These cap the rank lower bounds supplied by the specified formulas. In particular the first formula cannot yield $b-\kappa\le150$. For the corresponding raw dimension the [exact target](../../lean/Conway99/DimensionTargets.lean) is $r\ge1236+\kappa$. Alternatively $m\le334$ suffices for $b\le150$, as does $\dim\mathrm{periodSpace}\le41$ by the [period identities](../../lean/Conway99/BalancedPeriods.lean). Neither sufficient bound has been obtained.

The twelve statements from [the energy limit](../../lean/Conway99/ContactWindow.lean) through [the period comparison](../../lean/Conway99/DimensionTargets.lean) in the [audit](../../lean/Conway99/Audit.lean) passed blind statement review. Their axiom lists contain only the standard axioms. The joint export of 108 roots passed independent kernel replay.
