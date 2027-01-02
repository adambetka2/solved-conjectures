# Linear relations among square quadrics

## Question

For a finite simple graph with Mathlib parameters $99,14,1,2$ seek $450\le m\le550$ for $m=\dim_{\mathbb Q}\mathrm{squareSpace}(G)$. A strict crossing on this same dimension would answer [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) negatively, including asymmetric graphs. Use the [locked statement](../lean/Conway99/MathlibStatement.lean), [current bounds](../PROOF.md#current-bounds) and [prior-work comparison](literature_status.md#before-starting-work). [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open.

Over $\mathbb Q$ let $V$ have basis $x_i$ indexed by the vertices. Define $Q\subseteq\mathop{\mathrm{Sym}}\nolimits^2 V$ as the 2079-dimensional span of $x_i x_j-x_u x_v$ for squares $iujv$. Let $E,F$ be the adjacency eigenspaces of eigenvalues $3,-4$. The derivation taking $x_i$ to the sum of its neighbors acts on the symmetric matrix of a quadratic by $X\mapsto AX+XA$. Thus $m=\dim(Q\cap EF)$, with $EF$ denoting products of linear forms from the indicated spaces. The earlier [square tensors](archive/tensor_geometry.md) work in degree two.

Consider the kernel of multiplication $V\otimes Q\to\mathop{\mathrm{Sym}}\nolimits^3 V$. Every square generator times $x_t$ gives an edge between the two monomials $x_t x_i x_j$ and $x_t x_u x_v$. The linear relations are exactly flows with zero divergence. The question is whether the $3,-4$ decomposition forces a sufficiently large image of these flows in the mixed square space, or enough independent restrictions on that space to give the upper target. No rank implication is assumed.

## Multiplying the complementary quadrics

Use the [complementary space](../lean/Conway99/BalancedCancellation.lean) $U=\mathrm{modeImage}(G)\subseteq Q$ of dimension $2079-m$. For $H$ a vertex set take one $X_i\in U$ for each $i\in H$ and extend the family by zero. Read
```math
 X_i(j,k)+X_j(k,i)+X_k(i,j)
```
on unordered triples of distinct vertices which are not triangles. There are $\binom{99}3-231=156618$ such triples. Let $e_H$ be the nullity and $c_H$ the codimension of the image in this full space of triples, including any forced zeros. The [balance](../lean/Conway99/SquareSyzygyBalance.lean) and [kernel identity](../lean/Conway99/SquareSyzygyTerms.lean) give
```math
 |H|m+e_H+156618=2079|H|+c_H.
```
The kernel consists exactly of families for which the displayed cyclic expression vanishes on all ordered triples, including repetitions. The repeated cases follow by using the two common neighbors of a nonedge and the square sign. With input $Q$ in place of $U$ on all vertices the kernel has dimension at least 49203. This last number is for a different kernel.

## The forced equations

For a triangle $abc$ put $S_{ab}^c=\sum_{w\sim c,\ w\ne a,b}F_{abw}$ and $D_{ab}^a=\sum_{w\sim a,\ w\ne b,c} F_{abw}$ for a function $F$ of triples. On signed inputs the three cyclic $S$ sums add to zero by [cancellation](../lean/Conway99/SquareSyzygySides.lean), giving [231 independent equations](../lean/Conway99/SquareSyzygyTriangles.lean).

For $X\in U$ the three oriented edge entries of $XA$ around any triangle sum to zero by [squareSyzygy_circulation](../lean/Conway99/SquareSyzygyCirculation.lean). This gives a [separate equation](../lean/Conway99/SquareSyzygyPaths.lean) for each side,
```math
 S_{ab}^c-D_{ab}^a+D_{ac}^a-D_{ba}^b+D_{bc}^b=0.
```
To prescribe arbitrary values on the left assign a mark to each triangle corner. Give each edge the sum of its endpoint marks in its unique triangle. On each triple use the sum of its edge weights divided by 24. [Weights](../lean/Conway99/SquareSyzygyWeights.lean) and [marks](../lean/Conway99/SquareSyzygyMarks.lean) recover the mark at $c$ on the displayed left side. These 693 equations include the first 231.

## Targets

Put $r_H=c_H-693\ge0$. Omit $H$ for all vertices. The [remainder theorem](../lean/Conway99/SquareSyzygyRemainder.lean) gives
```math
 \boxed{99m+e=49896+r}.
```
By `squareSyzygy_targets` the exact tests are $e\le5444+r$ for $m\ge450$ and $r\le4652+e$ for $m\le550$. For any $|H|=95$, `squareSyzygy_below` makes $r_H\le1169+e_H$ equivalent to $m<450$. All three estimates are open.

For a relation in the full system choose rational weights $f$ and put $C_{ij}=\sum_k f_k X_i(j,k)$. The [skew readings](../lean/Conway99/SquareSyzygySkew.lean) $C_{ij}-C_{ji}$ cost 4851 dimensions. It suffices for $m\ge450$ to exhibit one $f$ for which they miss at most $593+r$ dimensions. On this kernel [contraction](../lean/Conway99/SquareSyzygyContraction.lean) gives
```math
 C=-\tfrac12\sum_k f_k X_k\in U,\qquad Cf=0.
```
The intersection of the kernels over all $f$ is zero. This does not bound the kernel for a single $f$.

## Verification

`lake build +Conway99.SquareSyzygyRemainder` succeeded. The two exports through `SquareSyzygyContraction` and then `SquareSyzygyRemainder` covered 41 and 24 declarations respectively, each using only `propext`, `Classical.choice` and `Quot.sound`. Both passed `leanchecker-paranoid`. Two fresh readers checked the compiled definitions and the 17 and 12 principal statements against Conway's question. Lean uses the [matrix and triple formulation](../lean/Conway99/SquareSyzygyTriples.lean). The polynomial interpretation is explanatory.

## Dual equations

Let $D_H$ consist of functions $F$ of nontriangle triples orthogonal to the image. [Duality](../lean/Conway99/SquareSyzygyDual.lean) gives $\dim D_H=c_H$. Extend $F$ by zero to all other triples, including repeated indices, and set $Z_i(j,k)=F_{ijk}$. The [ordered sum](../lean/Conway99/SquareSyzygySums.lean) and [difference theorem](../lean/Conway99/SquareSyzygyDifferences.lean) give
```math
 F\in D_H \iff \pi Z_i\in\mathrm{squareSpace}(G)\quad(i\in H),
 \qquad 2(\pi Z_i)_{jk}=F_{ijk}-F_{iuv}
```
where $\pi$ is the signed projection and $jukv$ a circuit. The difference identity holds for any $F$.

For any rational weights $f$, the [observation](../lean/Conway99/SquareSyzygyObservation.lean) $O_f F=\sum_{i\in H} f_i Z_i$ is symmetric with zero diagonal and has signed projection in the square space when $F\in D_H$. The rank is at most $4851-2079+m=2772+m$. Put $d_H=\dim(D_H\cap\ker O_f)$. Then
```math
 |H|m+e_H+153846\le2079|H|+m+d_H.
```
With all 99 input indices this gives $98m+e\le51975+d$. It suffices to show $d\le2022+e$ for $m\le550$. For any $|H|=93$ the bound $d_H\le1898+e_H$ would give $m<450$. Both conditions are open.

`lake build +Conway99.SquareSyzygyObservation` succeeded. All 20 further declarations used only the same three axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and 13 principal statements.

## Removing the 693 known equations

Use $O=O_{\mathbf1}$ summed over **all vertices**, even when the allowed multipliers form a smaller set $H$. For $j\ne k$ the [pair sum](../lean/Conway99/SquareSyzygyMarginal.lean) is $`(OF)_{jk}=\sum_{s\supseteq\{j,k\}}F(s)`$. For a symmetric matrix $W$ supported on edges, define $\omega(W)(s)$ as the sum of the three edge weights in $s$, divided by 24, giving missing edges weight zero. If $\omega(W)$ is in the cubic image, the three equations on a triangle give $W_{xz}+W_{yz}-W_{xy}=0$ and its cyclic variants. Hence $W=0$. The [lift](../lean/Conway99/SquareSyzygyEdgeLift.lean) thus adds exactly 693 dimensions to the cubic image.

The [normalization theorem](../lean/Conway99/SquareSyzygyNormalization.lean) identifies $r_H$ with the dimension of
```math
 N_H=\{F\in D_H:(OF)_{jk}=0\ \text{whenever }j\sim k\}.
```
The rank of $O$ on $D_H$ exceeds its rank on $N_H$ by exactly 693. The full identity becomes $99m+e=49896+\dim N_V$. The dimension in the upper test can thus be studied by local equations on a symmetric function of triples.

`lake build +Conway99.SquareSyzygyNormalization` succeeded. The 15 additional declarations used only the same three axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the ten main statements.

## Edge sums and square differences

Write $\nabla F=(\pi Z_i)_{i\in V}$. On an edge $ij$ let
```math
 C_{ij}=\sum_{k\sim i}F_{ijk},\qquad S_{ij}=C_{ij}+C_{ji},
```
and set both matrices to zero elsewhere. For $j,k\sim i$ one has $`F_{ijk}=2(\pi Z_i)_{jk}`$ by [the path identity](../lean/Conway99/SquareSyzygyWedges.lean). Thus $`C_{ij}=2((\pi Z_i)A)_{ji}`$ on edges. For $F\in D_H$ this row of $C$ sums to zero whenever $i\in H$, using $A(\pi Z_i)A=-12\pi Z_i$. In particular $s=\dim S(N_V)\le692$ by [squareSyzygy_edge_cost](../lean/Conway99/SquareSyzygyEdgeSums.lean).

A [flat function](../lean/Conway99/SquareSyzygyFlat.lean) is unchanged by replacing a diagonal $jk$ of a square by the other diagonal $uv$ in the triple $ijk$, even if the new indices repeat. This is equivalent to $\nabla F=0$. Such functions vanish on paths of length two and satisfy $S=0$. Let
```math
 b=\dim(N_H\cap\ker\nabla),\qquad
 u_H=\dim\nabla(N_H\cap\ker S).
```
The first number is independent of $H$. It counts the flat functions with zero sums on all edges. The second measures the remaining square differences missed by $S$. Writing $u=u_V$, the [edge tests](../lean/Conway99/SquareSyzygyEdgeTargets.lean) give
```math
 \boxed{99m+e=49896+s+u+b}.
```

| Sufficient condition | Conclusion |
|---|---|
| $b+u\le3960+e$ | $m\le550$ |
| $e\le5444+b+u$ | $m\ge450$ |
| $b+u_H\le476+e_H$ for one $\lvert H\rvert=95$ | $m<450$ |

All three conditions remain open. `lake build +Conway99.SquareSyzygyEdgeTargets` succeeded. The 22 new declarations used only the same three axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 14 principal statements.

## Fixed examples

The calculation used the [eight published examples as implemented here](../experiments/sister_graphs.py) and the [Golay coset model](../experiments/sister_dimensions.py) of order 243. All have degree 22 and common-neighbor counts 1 and 2. These are computations over finite fields. They establish no rational dimension or claim about order 99.

On each of the eight graphs, the columns of the full signed multiplication matrix are differences of two cubic monomials. Connect the two rows in each column, identifying all repeated indices with zero. Discard that component and the triangle rows. The remaining components have only degrees two and three.

| Graph | Only degree 2 | Both degrees | Only degree 3 | Rank of edge sums of flat functions | Normalized flat dimension |
|---|---:|---:|---:|---:|---:|
| G1 | 17820 | 17820 | 3487 | 2673 | 36454 |
| G2 | 7380 | 7 | 406 | 897 | 6896 |
| G3 | 9828 | 145 | 622 | 1035 | 9560 |
| G4 | 13608 | 1138 | 841 | 1896 | 13691 |
| G5 | 12960 | 327 | 678 | 1203 | 12762 |
| G6 | 9072 | 37 | 460 | 927 | 8642 |
| G7 | 9396 | 55 | 460 | 945 | 8966 |
| G8 | 9882 | 109 | 514 | 999 | 9506 |

Here the edge sums are the normalizing conditions $(OF)_{ij}$ for $i\sim j$, distinct from the path sums $S$. Components consisting of degree-two rows hit all three edges of just one triangle equally. The code checks this property and that the resulting columns span one dimension per triangle. It computes the remaining rank using the two edge differences in each triangle. The ranks agreed with `--prime 1801` and the default 3001.

In the Golay coset model take functions transforming under a translation character and a permutation of the five coordinates. The three translation indices below mean the zero character, the character with coefficients $(1,1,1,1,1)$, and the one with coefficients $(2,1,1,1,1)$ over $\mathbb F_3$. The permutation is cyclic in the first two cases and sends coordinate index $i$ to $2i\bmod 5$ in the last case. The twist gives its character exponent. The sign index selects inversion parity for translation index zero. Each function is specified by its slice at 0. The calculation rechecks the lifted kernel basis for permutation of the three arguments and the full mixed equations at 0. In both fields above:

| Translation, twist, sign | Normalized | Flat | Rank of $S$ | Rank using $C-C^t$ |
|---|---:|---:|---:|---:|
| 0, 0, 0 | 77 | 77 | 0 | 0 |
| 0, 0, 1 | 69 | 69 | 0 | 0 |
| 0, 1, 0 | 77 | 77 | 0 | 0 |
| 0, 1, 1 | 68 | 68 | 0 | 0 |
| 1, 0, 0 | 37 | 35 | 2 | 2 |
| 1, 1, 0 | 37 | 36 | 1 | 1 |
| 2, 0, 0 | 40 | 36 | 4 | 3 |
| 2, 1, 0 | 24 | 22 | 2 | 2 |
| 2, 2, 0 | 32 | 30 | 2 | 2 |

Use the same command with `--translation 2 --twist 0 --sign 0` in place of `--components ... --edge-rank`, for example. In the nine tested spaces $\ker S$ on normalized functions equals the flat subspace. This motivates testing $u=0$. The equalities do not cover all characters or give a theorem for 99.

## Support question

For a flat function and a rational value $t$, let $P$ contain all labels occurring in independent triples of value $t$ with no common neighbor. This applies also at $t=0$. Replacing $jk$ in such a triple $ijk$ by the opposite diagonal preserves this condition by [the label lemma](../lean/Conway99/SquareSyzygyLabels.lean).

The two pairs $ij,ik$ give four distinct common neighbors of their endpoints, all in $N(i)\cap P$. After the move the new pairs give four more, with [overlap](../lean/Conway99/SquareSyzygyOverlap.lean) $h_i=\mathrm{turn}(j,k,i)+\mathrm{turn}(k,j,i)$, the number of tips of square edges adjacent to $i$. Thus $|N(i)\cap P|\ge 8-h_i$.

[The support theorems](../lean/Conway99/SquareSyzygySupport.lean) imply $|P|\ge9$ when nonempty. At equality $P$ is a grid in the sense of `Diagonal.grids`, nine vertices of internal degree four. In every nonempty $P$ there is a single $i$ for which **every** witnessing pair satisfies $45\le |P|+9h_i$. Thus if each vertex has some witness with $h_i\le d$, then $|P|\ge45-9d$. The remaining question is to control the number of distinct components requiring tip coincidences, as well as the components of the other two types and $u$.

`lake build +Conway99.SquareSyzygySupport` succeeded. The 20 additions used only the same three axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 12 principal statements.

## Testing one weighted sum

For functions supported on components of degree three alone, the coefficient of a component in the $jk$ entry of $O_f$ is the sum of $f_i$ over tags $i$ for which $ijk$ belongs to that component. It agrees with the coefficient on the opposite diagonal. This gives one row per square. The same calculation can be phrased as multiplication by $\sum_i f_i x_i$ from degree two to degree three, followed by projection onto these components, and then transposition. The quadratic relations are $x_i^2=0$, $x_i x_j=0$ on edges, and equality of the two monomials on a square. Set the cubic monomials with a common neighbor to zero as well.

For the eight examples the deficits from full column rank were as follows at **each** of 1801 and 3001. Use `--components 1 2 3 4 5 6 7 8 --outer` for the first row and `--weighted` in place of `--outer` for the second. Vertex indices start at zero.

| Weights | G1 | G2 | G3 | G4 | G5 | G6 | G7 | G8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $1$ | 242 | 0 | 0 | 2 | 2 | 0 | 0 | 0 |
| $(i+1)^2+1$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

At order 99, injectivity for some $f$ would bound the number of these components by 2079. The existence of such an $f$ is open. This test omits the components containing degree-two vertices and does not test $u$.

## Exterior entries

For $D_i$ the 84 distinct nonneighbors of $i$, suppose $X\in\mathrm{squareSpace}(G)$ vanishes on $D_i\times D_i$. For a triangle $iab$ and $y\sim b$ in $D_i$, the [side and row identities](../lean/Conway99/SquareSyzygyRecovery.lean) give
```math
 (XA)_{ab}=12 X_{ay}=-(XA)_{ai}.
```
By [local recovery](../lean/Conway99/SquareSyzygyLocality.lean), the seven values $(XA)_{ab}$, one orientation of each matched edge $ab$ in $N(i)$, determine $X$. Reversing the orientation negates the value.

For $F\in D_V$ with $X_i=\pi Z_i$ zero on $D_i\times D_i$ for each $i$, the [wing equations](../lean/Conway99/SquareSyzygyWingSums.lean) give
```math
 S_{ij}-S_{ik}=3C_{ij}
```
on a triangle $ijk$. Therefore if $S$ is constant on each triangle then $F$ is flat. This conclusion does not require the edge normalization.

For arbitrary $H$, let $R_H$ read $2X_i(j,k)$ when $i,j,k$ form an independent triple. For $i\notin H$ read the entire $2X_i$ as well. This last requirement retains the unconstrained slices. The [exterior rank theorem](../lean/Conway99/SquareSyzygyOutsideRank.lean) gives
```math
 N_H\cap\ker S\cap\ker R_H=\mathrm{squareSyzygyFlat}(G),\qquad
 u_H=\dim R_H(N_H\cap\ker S).
```
Thus the unknown $u$ at all 99 vertices needs only the independent triples. At 95 vertices the four other slices must also be counted.

`lake build +Conway99.SquareSyzygyOutsideRank` succeeded. The 33 further declarations used only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 14 principal statements.

## Reduced system

Write $B_i$ for restriction to $D_i\times D_i$. The [star basis](../lean/Conway99/SquareSyzygyStarBasis.lean) gives
```math
 \ker(B_i|_{\mathrm{squareSpace}})=\langle \text{rotations of triangles through }i\rangle,
 \qquad \dim B_i(\mathrm{squareSpace})=m-7 .
```
Each block in this image has a unique mixed square extension $X$ with $(XA)_{ab}=0$ at the matched edges in $N(i)$. For the full signed space $Q$, [the kernel](../lean/Conway99/SquareSyzygyRawKernel.lean) has one coordinate for each of the 84 squares through $i$ and 12 for each of the seven matched edges. Thus $\dim B_i(Q)=1911$ and the [quotient](../lean/Conway99/SquareSyzygyBlockQuotient.lean)
```math
 \mathcal C_i=B_i(Q)/B_i(\mathrm{squareSpace})
```
has dimension $1918-m$.

Remove all triples forming paths, and also the **wings**. A wing consists of one edge $ab$ and a third vertex adjacent to the unique common neighbor of $a,b$ and to neither endpoint. These are [disjoint sets](../lean/Conway99/SquareSyzygyLocalTriples.lean) of [8316 paths](../lean/Conway99/SquareSyzygyPathFibers.lean) and [8316 wings](../lean/Conway99/SquareSyzygyWingFibers.lean). Write $T'$ for the remaining 139986 triples. Let $K$ restrict to $T'$ and $P$ extend by zero. Define
```math
 R_i f=B_i(\nabla_i Pf),\qquad R=(R_i)_{i\in V},
 \qquad Q_H f=(R_i f\bmod B_i(\mathrm{squareSpace}))_{i\in H}.
```
By [squareSyzygy_pad_block](../lean/Conway99/SquareSyzygyBlockReading.lean), $R_i K g=B_i(\nabla_i g)$ for all $g$. [The test](../lean/Conway99/SquareSyzygyBlockTest.lean) requires each block for $i\in H$ to extend independently. It gives $K(D_H)\subseteq\ker Q_H$. The reverse inclusion is not assumed.

Let $L_H$ be the codimension of the image of $Q_H$ in $\prod_{i\in H}\mathcal C_i$ and $U_H=\dim\ker Q_H$. The [block balance](../lean/Conway99/SquareSyzygyBlockBalance.lean) gives
```math
 |H|m+L_H+139986=1918|H|+U_H .
```
Let $D=\dim K(\ker\nabla)$ and $C_H=\dim R(\ker Q_H)$, using **all** blocks in $R$. By [squareSyzygy_free_balance](../lean/Conway99/SquareSyzygyReducedFlat.lean), $K(\ker\nabla)=\ker R$, $U_H=D+C_H$ and
```math
 \boxed{99m+L_V=49896+D+C_V}.
```
The following estimates are open.

| Estimate | Equivalent conclusion |
|---|---|
| $L_V\le5444+D+C_V$ | $450\le m$ |
| $D+C_V\le4652+L_V$ | $m\le550$ |
| $D+C_H\le3461+L_H$ for one $\lvert H\rvert=93$ | $m<450$ |

`lake build +Conway99.SquareSyzygyBlockQuotient` and `lake build +Conway99.SquareSyzygyReducedFlat` succeeded. The two exports contained 31 and 45 further declarations. All used only the three standard axioms and passed `leanchecker-paranoid`. Two fresh readers checked the compiled definitions and the 15 and 17 principal statements.

### Reduced comparison

In the Golay coset model, `--blocks` adds arbitrary signed entries on the local squares, imposes the full mixed equations and factors out solutions with zero triple data. The code checks every mixed equation on the resulting slice at 0 as well as character symmetry of the solution. For the three translation indices above, the results agreed at 3001 and 1801. Ranges give values per twist.

| Translation | Twist | Sign | Kernel | Flat | Change |
|---|---|---|---:|---:|---:|
| 0 | 0 | 0 | 61 | 58 | 3 |
| 0 | 0 | 1 | 47 | 47 | 0 |
| 0 | 1–4 | 0 | 59 | 57 | 2 |
| 0 | 1–4 | 1 | 46 | 46 | 0 |
| 1 | 0 | 0 | 19 | 18 | 1 |
| 1 | 1–4 | 0 | 18 | 18 | 0 |
| 2 | 0 | 0 | 27 | 26 | 1 |
| 2 | 1, 3 | 0 | 16 | 16 | 0 |
| 2 | 2 | 0 | 23 | 23 | 0 |

For example, the original normalized system in the first subspace was entirely flat. The reduced system there has three independent directions with nonzero changes. The counts are for selected character spaces over finite fields and supply no estimate at order 99.

### Canonical matrices at the roots

For $f\in\ker Q_V$ let $Y_i$ be the unique extension of $R_i f$ with $`(Y_i A)_{ab}=0`$ on matched pairs $a,b\in N(i)$. Put $`B_{ij}=Y_i(i,j)`$. Each row of $B$ has zero sum and vanishes on the diagonal and on edges. Write $\ell=\mathbf1^\top B$.

For `--canonical` in the Golay model the code chooses extensions, removes the triangle rotations, and checks the mixed equation, the fixed exterior block and the matched pairs. At both primes the five spaces with translation 0 and sign 0 gave $\mathop{\mathrm{rank}} B$ as a linear reading equal to the full change dimension in the table. All these $B$ were symmetric, were signed on squares, and satisfied $BA=4B$. In the two spaces with translation 1 or 2 and twist 0 the column sums detected the one change each. These checks are per character space.

With `--invariant 3 4 5` the same code uses the automorphisms of each given graph to test the fully invariant sector. Add `--with igraph` to the `uv` command. The respective reduced kernel dimensions were 12, 16 and 11 at both primes. All were flat, so these sectors give no test on a nonzero change.

An open question at order 99 is whether $B$ detects the changes and, on $\ker\ell$, is symmetric with $BA=3B$. This would give $C_V\le98+\dim\mathrm{farMode}(3)$ by the zero total of the column sums. The [positive rank formula](../lean/Conway99/BalancedPositive.lean) gives $792+k$ for the second summand. Even with this implication proved, the flat part and $L_V$ would need control.

### Exchanging two vertex weights

Let $T_H=\bigcap_{i\in H}\ker R_i$ on the free triples. Given $f\in\ker Q_H$, form its [canonical extensions](../lean/Conway99/SquareSyzygyCanonical.lean) $X_i$ at the vertices of $H$ using the [uniqueness statement](../lean/Conway99/SquareSyzygyBlockTest.lean). Write $\mathcal F_H$ for the image of this family of linear maps. The [dimension formula](../lean/Conway99/SquareSyzygyFields.lean) is
```math
 \dim\mathcal F_H+\dim T_H=U_H,\qquad
 \dim\mathcal F_V=C_V,\qquad \dim T_V=D .
```
For proper $H$, $T_H$ ignores the remaining blocks. The earlier $C_H$ reads them.

On $\mathcal F_H$ the [column sums](../lean/Conway99/SquareSyzygyRootSum.lean) $\ell_j(X)=\sum_{i\in H} X_i(i,j)$ have rank at most 98. Put $P_H=\ker\ell$. For $X,Y\in P_H$ set
```math
 B_u X=\sum_{i\in H} u_i X_i,\qquad
 E(X)(u,v,Y)=\langle B_vX,B_uY\rangle-\langle B_uX,B_vY\rangle ,
 \qquad \rho_H=\mathop{\mathrm{rank}}(X\mapsto E(X)).
```
The pairing takes the ordinary dot product over all ordered matrix entries. By [squareSyzygy_curvature_zero](../lean/Conway99/SquareSyzygyCurvature.lean), $X\in\ker E$ exactly when $\langle X_i,Y_j\rangle=\langle X_j,Y_i\rangle$ for every $i,j\in H$ and $Y\in P_H$.

[Regular elements of flat bilinear forms](https://luis.impa.br/papers/compos.pdf#page=4), especially Lemma 5, suggest this argument. The [rational pencil lemma](../lean/Conway99/SquareSyzygyPencil.lean) gives $B_v(\ker B_u)\subseteq\mathop{\mathrm{im}}B_u$ for any $u$ maximizing rank. The [exchange lemma](../lean/Conway99/SquareSyzygyExchange.lean) then makes $B_u$ injective on $\ker E$. The proof works with two different source spaces and over $\mathbb Q$. In particular, $\dim P_H\le m+\rho_H$.

The [bounds](../lean/Conway99/SquareSyzygyExchangeBounds.lean) are
```math
 \dim\mathcal F_H\le 98+m+\rho_H,\qquad
 98m+L_V\le49994+D+\rho_V .
```
The following estimates are sufficient and remain open.

| Theorem | Required estimate | Conclusion |
|---|---|---|
| `squareSyzygy_exchange_upper` | $D+\rho_V\le4003+L_V$ | $m\le550$ |
| `squareSyzygy_exchange_below` | $\dim T_H+\rho_H\le2913+L_H$ for one $H$ of size 93 | $m<450$ |

`lake build +Conway99.SquareSyzygyExchangeBounds` succeeded. The 31 additional declarations used only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 15 principal statements.

### Testing exchange

In the Golay model run `--directions` with `--with igraph`. At both primes the seven nonzero character spaces in the reduced table, transported by the stabilizer of 0, give 253 independent changes. The code checks the full rank of the 243 translation characters used, and independence of the changes by reading the root block together with the column sums. The block at 0 alone has rank 241. The column sums have rank 242 and restrict to rank 12 on that block's kernel. Their value at 0 and the sums on its eleven matched pairs recover those 12 dimensions. A second block at a neighbor recovers only 11 of the 12. The sum of the two canonical matrices has rank 250 as a reading on the 253 changes. Giving the second matrix weight 2 instead gives rank 251.

For the neighbor pair 0 and 1 the alternating pairing on the entire 253-dimensional space has rank 202. Thus exchange before restricting the column sums fails. The 11 independent changes with zero column sums here are invariant under translations and inversion. The reflection $x\mapsto i+j-x$ exchanges their matrices at $i,j$ by the same permutation for every family. It preserves the dot product, giving exchange for all pairs in that subspace. This explanation uses symmetries unavailable in the general question.

## Repeated square tags

Fix $g\in\ker\nabla$ and $t\in\mathbb Q$. Consider only independent triples with no common neighbor on which $g=t$, including the choice $t=0$. Let $P$ be their labels, $p=|P|$ and $o$ the number of ordered triples. The tag $i$ holds the other pair $j,k$ on a square. A single tag means all pairs at that tag are the two diagonals of just one square, in either order. Define $q_i$ on $i,j,k$ as the number of matched pairs between $N(i)\cap N(j)$ and $N(i)\cap N(k)$. This equals `Diagonal.turn G i j k`.

For a matched pair $a,b$ at $i$, the three side matchings on the triangle $i,a,b$ give [bijections](../lean/Conway99/SquareSyzygyAxis.lean) $L,R$ from the other twelve neighbors of $i$ to those at $a,b$ respectively and a permutation $\sigma$ with $R(d)\sim L(\sigma d)$. If $i,L(c),R(d)$ is in the level, then so is $i,L(\sigma d),R(c)$ by [three square moves](../lean/Conway99/SquareSyzygyAxisMove.lean). Two applications move both coordinates by $\sigma$.

If the tag $i$ is single, [both labels are fixed](../lean/Conway99/SquareSyzygyAxisReturn.lean). For a single tag with $q_i>0$, [all four tips](../lean/Conway99/SquareSyzygyFourTips.lean) across the opposite square are adjacent to $i$, so $q_j=q_k=2$. If $j$ is single too, [the frame is a grid](../lean/Conway99/SquareSyzygySingleGrid.lean). A nonempty level with fewer than 45 labels [either contains a grid or repeats a matched tag](../lean/Conway99/SquareSyzygySparseLabels.lean).

A present tag has at least four ordered pairs, and [a repeated one](../lean/Conway99/SquareSyzygyRootPairs.lean) at least eight. Write $r_i=1$ for at least eight pairs and $0$ otherwise, and $d_i=\max(8-|P\cap N(i)|,0)$. If every level triple has a nongrid frame, [the local inequality](../lean/Conway99/SquareSyzygyRepeatBound.lean) is $(2-r_i)d_i\le4(r_j+r_k)$. [Summing](../lean/Conway99/SquareSyzygyRepeatCharge.lean) gives $\sum_{i\in P}d_i+8p\le2o$. The [support bounds](../lean/Conway99/SquareSyzygySupportDebt.lean) are
```math
 4p\le o,\qquad p(117-p)\le18o .
```
Only the second needs the nongrid condition. In terms of the number $n$ of unordered triples in this part of the level, $o=6n$.

`lake build +Conway99.SquareSyzygySupportDebt` succeeded. The 53 further declarations used only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 15 principal statements.

## Counting short levels

For $g\in\ker\nabla$, let $t$ run over its values on the 139986 free triples. There exists such a $g$ with [at least $`D`$ distinct values](../lean/Conway99/SquareSyzygyFlatValues.lean). This uses separation of finitely many distinct linear readings over the infinite field $\mathbb Q$.

Let $F_t$ count all free triples of value $t$, and $o_t$ the ordered triples without a common neighbor from the preceding section. Let $Q_t$ count the latter ordered triples with $q_i=q_j=q_k=2$. With $G_9$ the number of grids, the [totals](../lean/Conway99/SquareSyzygyLevelWeight.lean) and [ordering constraint](../lean/Conway99/SquareSyzygyOrderedFree.lean) give
```math
 \sum F_t=139986,\quad \sum o_t=424116,\quad \sum Q_t=36G_9,\quad o_t\le 6 F_t .
```
A level containing even one such triple with a grid frame has $`Q_t\ge36`$ ([Lean](../lean/Conway99/SquareSyzygyGridRows.lean)).

Define
```math
 J_t=[540-12F_t-o_t-12Q_t]_+,\qquad
 U_t=[12F_t+o_t-540]_+,\qquad W(g)=\sum_t(J_t-U_t) .
```
The [flat dimension estimate](../lean/Conway99/SquareSyzygyFlatBudget.lean) is $540D\le2103948+432G_9+W(g)$ for some $g$. Using the existing [grid limit](../lean/Conway99/PeriodReach.lean) of 126, it suffices to show
```math
 W(g)+540\rho_V\le3779+540L_V
```
for all flat $g$ to get $m\le550$. The constants keep the integer rounding.

By the [level bounds](../lean/Conway99/SquareSyzygyLevelCharge.lean), $J_t>0$ implies $F_t<45$, $o_t<180$, no grid frame in the level, and $6J_t+p_t(117-p_t)\le3240$. Call a level **short** if it satisfies the first three of these conditions and either

- $o_t=0$, or
- $p_t<45$ and a matched tag occurs with at least eight ordered pairs.

Let $s(g)$ count short levels. The [obstruction](../lean/Conway99/SquareSyzygyShortLevels.lean) gives
```math
 m\ge551 \quad\Longrightarrow\quad
 \exists g\in\ker\nabla,\qquad 7+L_V\le s(g)+\rho_V .
```
Thus the upper target follows if $s(g)+\rho_V\le6+L_V$ for every flat $g$. These are sufficient tests. The estimates on the exceptions are open.

### Fixed graph test

Run `--components 1 2 3 4 5 6 7 8 --support` in the earlier command. Every component involving both degrees two and three has at least 45 free triples on those graphs. Every component entirely of degree three with fewer than 30 triples has six triples, on nine labels of internal degree four. These are counts on the eight graphs of order 243. No statement about all graphs of order 99 follows from them.

`lake build +Conway99.SquareSyzygyShortLevels` succeeded. The 38 further declarations used only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 14 principal statements.

## Claws and square moves

Consider a value $t$ of a flat function $g$ on the free triples. A **claw** is an independent triple $S$ of value $t$ with a common neighbor $x$. Its center $x$ is unique because two vertices have at most two common neighbors. Let $n_t$ count the claws.

Write $`S=\{a,b,d\}`$. In the square on $b,d$, let $y$ be the common neighbor other than $x$. Flip $b,d$ to $x,y$ and then flip $a,y$ in $`\{a,x,y\}`$. The new independent triple has center $a$. The [graph of these moves](../lean/Conway99/SquareSyzygyClawGraph.lean) is simple and [cubic](../lean/Conway99/SquareSyzygyClawChart.lean). Write $c(X)$ for the center of a claw $X$ and $f(X,A)$ for the label $y$ of a move from $X$ to $A$. Each edge gives a free triple with just one adjacent pair. This triple [determines the edge](../lean/Conway99/SquareSyzygyClawEdges.lean), giving
```math
 5n_t\le 2F_t.
```
If $o_t=0$, [recovery](../lean/Conway99/SquareSyzygyClawCover.lean) gives at least one claw.

At $X$ use the three labels $c(A)$ for neighbors $A$ of $X$ and the six labels $f(A,B)$ for paths $X,A,B$ with $B\ne X$. These nine labels lie in $N(c(X))$. Call $X$ clear if they are distinct. Labels can coincide elsewhere.

- At a clear $X$ the [second layer](../lean/Conway99/SquareSyzygyCubicLayer.lean) contains six independent vertices. Each vertex of the cubic graph has [at most two neighbors in it](../lean/Conway99/SquareSyzygyCubicExpansion.lean). For a path $X,A,B,Z$ without immediate reversals the label $f(A,B)$ is a common neighbor of the distinct vertices $c(X),c(Z)$. For a path of length two the two common neighbors are the middle center and the label on its third edge. The nine distinct labels prevent two different paths of length two from ending together, or a path of length three from ending in the second layer.
- The six vertices have 18 incident edges to vertices outside the layer, none to $X$. Thus [one clear vertex](../lean/Conway99/SquareSyzygyCubicRoot.lean) gives $n_t\ge16$.
- Adjacent clear vertices give disjoint second layers. Their 36 incidences receive at most two contributions from each of the 14 vertices in the layers and the original edge, and at most three from any other vertex. Hence $n_t\ge17$, and degree three forces even order. This [proves](../lean/Conway99/SquareSyzygyClawCount.lean) $F_t\ge45$.

For $o_t=0$ and $F_t<45$, [squareSyzygy_claw_small](../lean/Conway99/SquareSyzygyClawLevels.lean) gives two possibilities. Either $6\le n_t<16$ and no claw is clear, or $n_t=16$, $F_t\ge40$ and at least eight claws are not clear. In both cases each edge has an endpoint that is not clear.

### Deficit test

On each short level put $d_t=10(18-n_t)$ if $o_t=0$, and $d_t=180-o_t$ otherwise. Write $K(g)$ for their sum. The [deficit bounds](../lean/Conway99/SquareSyzygyClawBudget.lean) give $0<d_t\le126$ and $W(g)\le3K(g)$. If $m\ge551$, for some flat $g$ both
```math
1260+180L_V\le K(g)+180\rho_V,\qquad
70+10L_V\le7s(g)+10\rho_V.
```
In particular $\rho_V\le L_V$ would require at least ten short levels. To prove $m\le550$ it suffices to show $K(g)+180\rho_V\le1259+180L_V$ for every flat $g$. The flat dimension argument below reduces this estimate to a rank comparison.

`lake build +Conway99.SquareSyzygyClawBudget` succeeded. The 68 further declarations used only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 15 principal statements.

Run `--components 1 2 3 4 5 6 7 8 --claws`. Some components with 18 claws have no clear vertices, for example all 144 such components in G3. All 17820 components with 18 claws in G1 have all their vertices clear. In all eight examples, at every root in the graphs of claws, the six second steps have distinct endpoints, the twelve third steps miss these six endpoints, and each third endpoint occurs at most twice. This last test allows label coincidences. It is an experimental observation on the eight fixed graphs.

## Reduction to five cycles

For $t$ attained on a free triple with $o_t=0$, [squareSyzygy_claw_pentagon](../lean/Conway99/SquareSyzygyClawPentagon.lean) gives
```math
 F_t<45\quad\Longrightarrow\quad
 10\le n_t\le16,\qquad J_t\le240,
```
and the claw graph contains a five-cycle and no four-cycle. A five-cycle here means a cycle of moves. The centers alone do not specify the moves.

The proof uses a cubic graph equipped with a center map $c$ and an edge label $f$. Centers map edges to edges and nonreturning two-step paths to pairs of distinct nonneighbors. On $X,A,B$ the label $f(A,B)$ is adjacent to $c(X)$, symmetric under reversing the edge, and distinct from the centers at both endpoints. These assumptions hold by the [chart theorem](../lean/Conway99/SquareSyzygyClawChart.lean) and `squareSyzygy_claw_proper`.

- Without four- or five-cycles, order below 18 forces three paths of length three between the same endpoints. The eight vertices on the paths have six further neighbors. If two more vertices remain, their neighborhoods [partition those six](../lean/Conway99/SquareSyzygyRimPartition.lean). Two of the three middle edges must have a common label. The [label transfer](../lean/Conway99/SquareSyzygyThetaArm.lean) then violates uniqueness of the common neighbor across an edge, giving the [order bound](../lean/Conway99/SquareSyzygyThetaOrder.lean).
- On a four-cycle $X,A,Z,B$ the label $f(X,A)$ is the common neighbor of $c(Z),c(B)$. [Returning through the third neighbor](../lean/Conway99/SquareSyzygyCycleReturn.lean) forces an edge with centers $f(X,A),c(Z)$. Each of the four original centers and four edge labels occurs at least twice as a center, and a ninth center occurs. [Even order gives at least 18](../lean/Conway99/SquareSyzygyCycleOrder.lean).

Under $\rho_V\le L_V$ and $m\ge551$, `squareSyzygy_claw_obstruction` gives one flat $g$ with at least ten short levels. Each has either a five-cycle of claws or a repeated matched tag on a triple without a common neighbor. The next argument excludes the five-cycle alternative for a short level.

`lake build +Conway99.SquareSyzygyClawPentagon` succeeded. The 88 further declarations used only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 15 principal statements.

## The centered minimum

Let $B$ be any nonempty finite cubic simple graph with a chart as in the five-cycle reduction and $c(i)\ne f(i,j)$ for every oriented edge $ij$. For an ambient graph $G$ with the prescribed parameters, [SquareSyzygyChart.minimum](../lean/Conway99/SquareSyzygyChartMinimum.lean) gives $|V(B)|\ge18$. No injectivity of $c$ or distinctness of the edge labels is assumed. Applying this to a flat $g$, [squareSyzygy_claw_eighteen](../lean/Conway99/SquareSyzygyClawMinimum.lean) gives
```math
 n_t>0\quad\Longrightarrow\quad n_t\ge18,\qquad F_t\ge45.
```

Here are the ingredients of the order bound. Write $n=|V(B)|$, $C=c(V(B))$ and $`Y=\{f(i,j):ij\in E(B)\}`$.

1. Suppose $n<18$. The closed ball of radius two at each node contains ten nodes. If $x\ne z$ have the same center, this ball at $x$ misses $z$ and all three neighbors of $z$. Even order leaves room for at most two further nodes. Each neighbor $d$ of $z$ requires [a further node](../lean/Conway99/SquareSyzygyChartInjection.lean) whose center is adjacent to both $c(x)$ and $c(d)$. These three nodes are distinct, proving injectivity.
2. With $c$ injective, a [path of length three](../lean/Conway99/SquareSyzygyShortcutRepeat.lean) without immediate reversals has nonadjacent endpoint centers. Otherwise the endpoints and the middle label form a triangle in $G$. The [transfer](../lean/Conway99/SquareSyzygyShortcutTransfer.lean) gives two distinct labels with a common neighbor at each of its three vertices, contradicting the common-neighbor counts. This forces [disjointness](../lean/Conway99/SquareSyzygySeparateLabels.lean) of $C$ and $Y$.
3. For $y\in Y$ write $e_y$ for the number of endpoints of edges labeled $y$, $a_y=|N_G(y)\cap C|$ and $u_y=n-e_y-a_y$. The edges with this label form a matching and $a_y\ge4$. Each endpoint has its other two neighbors among the $a_y$ nodes. The remaining $u_y$ nodes induce a graph of minimum degree at least two by label transfer, giving $`u_y=0`$ or $`u_y\ge5`$ ([Lean](../lean/Conway99/SquareSyzygyUnusedNeighbors.lean)).
4. Testing the projection $(3I-A+J/9)/7$ on indicators of $C,Y$ gives the [inequality](../lean/Conway99/SquareSyzygyLabelTotal.lean)
```math
 \sum_{y\in Y}\big[8(18-n)+2(36-n)(a_y-4)\big]\le3n^2.
```
The [five labels](../lean/Conway99/SquareSyzygyChartLabels.lean) around an edge first exclude $n=10$. For $n=12,14$ the [incidence bound](../lean/Conway99/SquareSyzygyLabelCost.lean) makes each summand at least $(n+1)e_y$, contradicting $\sum e_y=3n$.
5. For $n=16$, [three labels with $`e_y>4`$ or five with](../lean/Conway99/SquareSyzygyHeavyLabels.lean) $`a_y\ge6`$ are impossible. The first uses $a_y\ge8$ when $e_y>4$. For the second, five such labels together with five others violate positivity on [indicators weighted by](../lean/Conway99/SquareSyzygyFiveLabels.lean) $`9,10,4`$. Fewer than ten labels require a label with $e_y>4$ and then some five labels have at least 32 incidences with $C$, above the limit of 31.
6. Two different five-cycles sharing two successive edges give [three labels with](../lean/Conway99/SquareSyzygyRingBranches.lean) $`e_y>4`$. Excluding this overlap forces [six distinct center neighbors](../lean/Conway99/SquareSyzygyRingNeighbors.lean) of the label of each edge of a five-cycle. These five distinct labels are impossible by step 5. This finishes the order bound.

Thus [squareSyzygy_short_repeated](../lean/Conway99/SquareSyzygyClawMinimum.lean) leaves only levels with no claws, $0<o_t<180$, $p_t<45$ and a repeated matched tag. If $m\ge551$ and $\rho_V\le L_V$, `squareSyzygy_repeated_obstruction` requires at least ten such levels for a single flat $g$. The argument below eliminates the remaining short levels.

`lake build +Conway99.SquareSyzygyClawMinimum` succeeded. The 120 further declarations in three exports passed `leanchecker-paranoid` and used at most the three standard axioms. Three fresh readers checked the compiled definitions and the 15, 16 and 13 principal statements respectively, including a recheck after removing a duplicate graph hypothesis.

## The outer move graph

At a fixed value of a flat $g$, let $W$ consist of the unordered independent triples with no common neighbor. Join two triples when they share a tag and the other two labels on each side form opposite pairs of one square in $G$. This [graph on triples](../lean/Conway99/SquareSyzygyOuterGraph.lean) differs from the graph on claws above. Each node has three neighbors and the three incident tags are precisely its elements. On any nonbacktracking walk of length three, successive tags are distinct nonneighbors in $G$ while the first and third tags are adjacent.

The tag rules [exclude triangles and pentagons](../lean/Conway99/SquareSyzygyOuterCycles.lean) in the move graph. A pentagon would give ten vertices in $G$ spanning at least twenty edges, whereas [squareSyzygy_ten_vertices](../lean/Conway99/SquareSyzygyTenVertices.lean) bounds this number by nineteen. Since $o_t=6|W|$ and $|W|$ is even, [squareSyzygy_short_order](../lean/Conway99/SquareSyzygyOuterCycles.lean) gives $1\le|W|\le28$ and $o_t\le168$ at any short level.

`lake build +Conway99.SquareSyzygyOuterCycles` succeeded. The forty further declarations passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and fourteen principal statements.

## The flat dimension

The remaining short levels are excluded. Write $n_i$ for the number of ordered pairs $(j,k)$ with $`\{i,j,k\}\in W`$. Thus $n_i/4$ counts squares carrying tag $i$, and $\sum_i n_i=o_t$. Assume no triple of $W$ has a grid frame. The key [local inequality](../lean/Conway99/SquareSyzygyLoadMinimum.lean) is
```math
 n_i>0 \quad\Longrightarrow\quad \sum_{a\sim i} n_a\ \ge\ 3n_i+20 .
```
Here are the steps.

1. For a row $(j,k)$ at $i$, write $\tau_i(j,k)$ for the number of matched pairs between the two sets of common neighbors $C(i,j)$ and $C(i,k)$. Put $K_i=\sum_{(j,k)}\tau_i(j,k)$. A row with two matches forces $`n_i\ge12`$ ([Lean](../lean/Conway99/SquareSyzygyLockedGrid.lean)). Indeed, below twelve the [axis permutation](../lean/Conway99/SquareSyzygyRowMinimum.lean) fixes both coordinates of every matched row. With two matches the resulting sides in both directions complete the grid.
2. With two matches at least one ordering has an axis step which drops to one match. At the destination the single match determines the axis. The square rules then [recover the ordered source](../lean/Conway99/SquareSyzygySingleTurn.lean). Thus [at most twice as many](../lean/Conway99/SquareSyzygyTurnBudget.lean) ordered rows have two matches as have one. This gives $3K_i\le5n_i$, and $`2K_i+20\le5n_i`$ ([Lean](../lean/Conway99/SquareSyzygyTurnCost.lean)) for $n_i\ge8$, using step 1 below twelve.
3. For each $b\in C(i,j)$ let $a$ be its other member. [Transfer](../lean/Conway99/SquareSyzygyLoadTransfer.lean) the row to $(b,k)$ at $a$. Assign it weight 4, reduced to 2 if $i$ has a neighbor in $C(b,k)$. These weights sum to $8-2\tau_i(j,k)$ for the original row. At each neighbor $a$ a [whole square](../lean/Conway99/SquareSyzygySquareShares.lean) receives at most 4. On either diagonal at most one endpoint is adjacent to $i$, and if both diagonals contribute then both weights are reduced. Hence $\sum_{a\sim i}n_a\ge8n_i-2K_i$. This proves the local inequality for $n_i\ge8$ and for all nonempty rows without matches.
4. In the remaining case $n_i=4$ and some row has a match. Both members of $C(i,j)$ and both members of $C(i,k)$ [carry at least two squares each](../lean/Conway99/SquareSyzygyTipLoads.lean). Their loads sum to at least 32 as required.

Apply the [projection](../lean/Conway99/SquareSyzygyLoadProjection.lean) $(3I-A+J/9)/7$ to $n$. Positivity gives $o_t\ge180$ whenever $W$ is nonempty and has no grid frame. This gives the [minimum of thirty](../lean/Conway99/SquareSyzygyOuterMinimum.lean) unordered triples. Together with the centered minimum it gives `squareSyzygy_no_short` and $W(g)\le0$ for every flat $g$, where $W(g)$ is the excess defined above.

Consequently [squareSyzygy_free_grid_bound](../lean/Conway99/SquareSyzygyFlatDimension.lean) gives $5D\le19481+4g_9$. The existing bound $g_9\le126$ gives $`D\le3997`$. With the full block test,
```math
 99m+L_V\le53893+C_V,\qquad 98m+L_V\le53991+\rho_V .
```
Either $C_V\le L_V+655$ or $\rho_V\le L_V+6$ suffices for $m\le550$. These are outstanding rank comparisons. The lower target $m\ge450$ requires $L_V\le5444+D+C_V$ by the exact balance.

`lake build +Conway99.SquareSyzygyFlatDimension` succeeded. The 57 declarations in two further exports passed `leanchecker-paranoid` and used at most the three standard axioms. Two fresh readers checked the compiled definitions and the 11 and 15 principal statements respectively.

## Weighted root rows

Use the [canonical matrices](#canonical-matrices-at-the-roots) $`Y=(Y_i)_{i\in V}`$ of one common triple function in $\ker Q_V$. Their space $\mathcal F$ has dimension $C=C_V$. Set $L=L_V$, $M=\mathrm{squareSpace}(G)$, $`B(Y)_{ij}=Y_i(i,j)`$ and
```math
 N=\pi\{Z=Z^\top: ZA=-4Z\},\qquad
 n=\dim\{Z=Z^\top: ZA=-4Z,\ \pi Z=0,\ \textstyle\sum_i Z_{ii}=0\}.
```
Every member of $M$ pairs to zero with $N$ for the entrywise pairing. Indeed $\pi$ is an orthogonal projection fixing $M$, and the mixed equation on $X\in M$ implies $\langle X,Z\rangle=0$ for every such negative form $Z$. Thus $M\cap N=0$. Since $\dim N=989-n$ by [negative_rank](../lean/Conway99/BalancedForms.lean), [the image of $`Q`$ in the quotient](../lean/Conway99/SquareSyzygyRootQuotient.lean) by $M+N$ has dimension $1090+n-m$.

For arbitrary rational weights $r$ on vertices, define [the test](../lean/Conway99/SquareSyzygyWeightedRoots.lean)
```math
 T_r(Y)=[\pi(\mathop{\mathrm{diag}}(r)B(Y))]\bmod(M+N),\qquad
 \eta_r=\dim\ker T_r .
```
Rank and nullity give $C+m\le1090+n+\eta_r$. The [weighted bound](../lean/Conway99/SquareSyzygyWeightTarget.lean) follows from the flat dimension estimate.
```math
 500m+5L\le274411+4g_9+5(n+\eta_r).
```
Hence $n+\eta_r\le116+L$ at **one** weight suffices for $m\le550$. The precise sufficient inequality is $4g_9+5(n+\eta_r)\le1088+5L$. A [necessary condition](../lean/Conway99/SquareSyzygyWeightKernel.lean) for $m\ge551$ is a maximum-rank $r$ with
```math
 117+L\le n+\eta_r,\qquad
 T_s(\ker T_r)\subseteq\mathop{\mathrm{im}} T_r\quad\text{for every }s .
```
The second inclusion follows by varying a regular member of a linear family. In particular every single row of $B(Y)$, isolated and projected to the quotient, must land in the same image when $T_r(Y)=0$. This gives no upper estimate on $\eta_r$ by itself.

At unit weight let $\ell(Y)=\mathbf1^\top B(Y)$. The [column sum argument](../lean/Conway99/SquareSyzygyRootDetection.lean) gives $\eta_{\mathbf1}\le98+\dim(\ker T_{\mathbf1}\cap\ker\ell)$. If, on $\ker\ell$, the root table determines $Y$, is signed on the squares and satisfies $BA=3B$, then this intersection vanishes by [squareSyzygy_pure_root](../lean/Conway99/SquareSyzygyRootModes.lean). These hypotheses and $n\le18+L$ would suffice for $m\le550$. Both estimates remain open.

`lake build +Conway99.SquareSyzygyWeightKernel` succeeded. The 38 further declarations passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and the 16 principal statements.

### The weighted test at order 243

The calculations used primes 3001 and 1801. In the Golay model the code takes the 253 directions from [the exchange test](#testing-exchange). It uses the two translation characters $\chi_1,\chi_2$ with coefficients $(1,1,1,1,1)$ and $(2,1,1,1,1)$ over $\mathbb F_3$. For the quotient it first applies $X\mapsto AX+XA+X$ to signed matrices to remove $M$, then eliminates the span of the images of the signed projections of all 6105 symmetric products of negative eigencharacters. This span has rank 5984 at both primes.

| Weight | Rank on these 253 directions at both primes |
|---|---:|
| $1$ | 11 |
| $\chi_1$ | 250 |
| $\chi_2$ | 251 |
| $1+\chi_1+\chi_2$ | 253 |
| $1+2\chi_1+3\chi_2$ | 253 |

The field matters for another number printed by the program. The rank of the three maps concatenated **horizontally**, which allows three independent inputs, was 511 at 3001 and 510 at 1801. The table uses only a single common input. Neither computation certifies the rational bound at order 99.

## Reading a negative form locally

Write $`\mathcal N=\{Z=Z^\top:ZA=-4Z,\ \pi Z=0\}`$, of dimension $n+1$. Subscripts on $\mathcal N$ indicate rows required to vanish. Let $S_x\subseteq\mathcal N_x$ additionally require the whole principal block on $N(x)$ to vanish. All these spaces include the zero form, and no normalization is imposed on the diagonal.

If $Z\in\mathcal N_x$ then $Z_{ij}=0$ at any two distinct nonadjacent neighbors of $x$. Indeed the opposite diagonal contains $x$. The eigenvector equation at $x$ for row $i$ gives $Z_{ii}+Z_{ij}=0$ at its matched neighbor $j$, hence $Z_{ii}=Z_{jj}$. Thus the [whole block](../lean/Conway99/SquareSyzygyNegativeStar.lean) costs only seven more numbers after reading the root row. The [root row](../lean/Conway99/SquareSyzygyNegativeRows.lean) costs at most 44 by its eigenvalue.

To read a neighbor row $y$ after $x$, first read $Z_{yy}$. When this is zero the row vanishes on $N(x)$. The [local eigenspace](../lean/Conway99/LocalColumns.lean) has dimension 30 there. If both $x,y$ rows vanish then the remaining vertex $z$ of their triangle has $Z_{zz}=0$. Its row vanishes on both neighborhoods, so its cost is at most 19 by [neighborMode_site_kernel](../lean/Conway99/NeighborModeValues.lean).

The [edge](../lean/Conway99/SquareSyzygyNegativeEdge.lean) and [triangle](../lean/Conway99/SquareSyzygyNegativeTriangle.lean) estimates give the following local tests. Each row of the table suffices independently, at any choice of the given vertices and a rational weight $r$.

| Readings | Remaining space $K$ | Upper bound on $n-\dim K$ | Sufficient upper bound on $\dim K+\eta_r$ for $m\le550$ |
|---|---|---:|---:|
| Row $x$, then the seven diagonal entries | $S_x$ | 50 | $66+L$ |
| Rows of an edge $xy$ | $\mathcal N_{xy}$ | 74 | $42+L$ |
| Rows of a triangle $xyz$ | $\mathcal N_{xyz}$ | 93 | $23+L$ |
| Rows at $x$ and neighbors $y,z$ | $\mathcal N_{xyz}$ | 105 | $11+L$ |

If $m\ge551$, [squareSyzygy_weight_local](../lean/Conway99/SquareSyzygyNegativeTarget.lean) supplies a single maximizing weight for which the upper estimates in the **last column** all fail at every choice of vertices. The third column is unconditional.

The `--root-test` command also computes these ranks in the example of order 243. For each translation sector the program solves for the kernel of signed projection on the negative products, using the eigenvalue $-5$ there. At both primes the full dimension was 121. Reading the diagonal gave rank 111, and reading all edges gave rank 121. The row at 0 had rank 110, rising to 121 with the diagonal of its neighbors. The chosen edge and its triangle both had rank 120. The chosen induced path and pair of nonneighbors each had rank 121. The vertices in these last checks are fixed by the order of the neighbor list in the program.

`lake build +Conway99.SquareSyzygyNegativeTarget` succeeded. The 25 further declarations passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and the 15 principal statements.

## Deleting rows

Let $S$ be any rational matrix space on the vertices of a graph with the prescribed parameters. Assume all matrices are symmetric, vanish at edges and on the diagonal, and a zero on one diagonal of a square forces a zero on the other. The last condition works with either sign convention. Suppose each nonzero row of each matrix has at least $d>0$ nonzero entries. Write $r_i(S)$ for the dimension of all possible rows at $i$, and $S_x$ for the kernel of reading row $x$.

Here is a [dimension bound](../lean/Conway99/SquareSyzygyRowBound.lean) for such spaces.
```math
 \dim S\le\sum_i F_d(r_i(S)),\qquad
 F_d(0)=0,\quad 3F_d(r)+(d+r-1)(F_d(r)-F_d(r-1))=r\quad (r>0).
```
For $d=1$ it gives $4\dim S\le\sum_i r_i(S)$. Larger $d$ reduces the cost. The following three ingredients explain the calculation.

1. For $j\in N(x)$ let $c_j$ be the rank of row $j$ restricted to $N(x)$. Every matrix in $S_x$ vanishes there. Thus $r_j(S)-r_j(S_x)\ge c_j$. For $X,Y\in S$, read the rows of $X+w_jY$ at $j$, restricted to $N(x)$, with distinct rational weights $w_j$. If the readings all vanish and $xuyv$ is a square, then $X_{xy}+w_uY_{xy}=X_{xy}+w_vY_{xy}=0$. Both rows at $x$ are determined. This [two-row argument](../lean/Conway99/SquareSyzygyRowWeights.lean) proves $`\sum c_j\ge2r_x(S)`$ ([Lean](../lean/Conway99/SquareSyzygyNeighborLoss.lean)).
2. Put $r=r_x(S)>0$. The row at $x$ is nonzero somewhere in $S$ at [at least $`d+r-1`$ positions](../lean/Conway99/SquareSyzygyRowSupport.lean). Indeed one can set any $r-1$ such entries to zero and keep a nonzero row. Each of these active positions $i$ is outside $N[x]$, and $r_i(S_x)<r_i(S)$ by symmetry.
3. Choose $x$ of least positive row rank. The [increments](../lean/Conway99/SquareSyzygyRowCost.lean) of $F_d$ are nonnegative and nondecreasing. By [convexity](../lean/Conway99/SquareSyzygyRowConvex.lean), at a row of rank at least $r$, a loss of $b$ dimensions decreases its cost by at least $bF_d(r)/r$. A loss of at least one decreases it by at least $F_d(r)-F_d(r-1)$. The [total decrease](../lean/Conway99/SquareSyzygyRowBudget.lean) from the root, its neighbors, and its active nonneighbors is therefore at least $r$, exactly the dimension lost on passing to $S_x$. Induct.

For the positive eigenspace the guaranteed distance is [at least twelve](../lean/Conway99/SquareSyzygyPositiveDistance.lean). Let $P$ be the positive support of a real vector at eigenvalue 3 and $x$ a point of positive maximum. Then
```math
 9 f_x\le 3\sum_{y\in N(x)\cap P} f_y
 \le f_x\sum_{y\in N(x)\cap P} |P\cap N(y)|
 \le 2(|P|-1) f_x .
```
For the [last inequality](../lean/Conway99/SquareSyzygyPositiveNeighbors.lean), count the occurrences of $x$ and its positive neighbors together, then use at most two common neighbors for each other vertex. This gives six positive entries. A nonzero vector is centered, so the same reasoning gives six negative entries. Lean proves the statements over $\mathbb Q$.

`lake build +Conway99.SquareSyzygyPositiveDistance` succeeded. The 61 further declarations passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and the 18 principal statements.

## Positive rows outside a neighborhood

Let $\mathcal E$ consist of signed matrices with $ZA=3Z$, and $\mathcal S_x$ of members vanishing on every row in $N[x]$. The [anchor bound](../lean/Conway99/SquareSyzygyPositiveAxes.lean) gives
```math
 \dim\mathcal E\le340+\dim\mathcal S_x.
```
Read row $x$ first at cost at most 40. When it vanishes the block on $N(x)$ is zero. At a matched pair $y,z$ in $N(x)$, the row at $y$ vanishes on the neighborhoods of $x,y$, at cost at most 29. With this row also zero, the row at $z$ is supported outside the three closed neighborhoods of $x,y,z$, so costs at most 18 by [outer_mode_ranks](../lean/Conway99/OuterModes.lean). These [row costs](../lean/Conway99/SquareSyzygyPositiveRows.lean) apply to the first six matched pairs. At the [last pair](../lean/Conway99/SquareSyzygyPositiveLast.lean) the two rows sum to zero. Both are supported outside all three neighborhoods, so the pair costs 18 together. This gives $40+6(29+18)+18=340$.

For $i\in D_x$, put $r_i=r_i(\mathcal S_x)$. Let $x,u,i,v$ be the square determined by $x,i$. Row $i$ [lies in the positive eigenspace supported outside the closed neighborhoods of the four vertices](../lean/Conway99/SquareSyzygyPositiveExterior.lean). This is only an inclusion. Possible rows may have much smaller dimension. Define
```math
 E_x=\sum_{i\in D_x}(r_i-13)_+,\qquad
 e=\dim\ker\ell-\dim(B(\ker\ell)\cap\mathcal E).
```
Here $B$ and $\ell$ act on the canonical fields. Thus $e$ counts the dimension lost on $\ker\ell$ through zero root tables and through tables outside $\mathcal E$. The earlier recovery hypothesis implies $e=0$.

By row deletion and the [excess calculation](../lean/Conway99/SquareSyzygyPositiveExcess.lean),
```math
 \dim\mathcal S_x\le\sum_{i\in D_x}F_{12}(r_i),\qquad
 4\dim\mathcal S_x\le822+E_x.
```
Indeed $84F_{12}(13)<823/4$ and each increment is at most $1/4$. The [root defect estimate](../lean/Conway99/SquareSyzygyPositiveDefect.lean) gives
```math
 C_V\le438+\dim\mathcal S_x+e,\qquad
 495m+5L\le271151+4g_9+5(\dim\mathcal S_x+e).
```
It follows that $E_x+4e\le49+4L$ for **one** root suffices for $m\le550$. In particular if all 84 row ranks at one root are at most 13, then $\dim\mathcal S_x\le205$ and $\dim\mathcal E\le545$. In this case $e\le12+L$ suffices. Conversely, [squareSyzygy_square_obstruction](../lean/Conway99/SquareSyzygyPositiveTarget.lean) requires a square through **every** root supporting at least fourteen independent exterior positive modes if $m\ge551$ and $e\le12+L$. The bounds on $E_x$ and $e$ remain open.

`lake build +Conway99.SquareSyzygyPositiveTarget` succeeded. The 28 further declarations passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and the 18 principal statements.

## Counting single matches

Keep the notation from [the flat dimension](#the-flat-dimension). Each ordered independent triple $(i,j,k)$ without a common neighbor has three turn counts $a=\tau_i(j,k)$, $b=\tau_j(i,k)$, $c=\tau_k(i,j)$. Write
```math
 w(i,j,k)=2a-5[a=2]-2[b=2].
```
Let $s_i$ be its sum over the ordered pairs in the row at $i$ at level $t$, and $W_t=\sum_i s_i$. This choice [gives at least 33](../lean/Conway99/SquareSyzygySavingTotal.lean) for each ordered nonedge $(i,j)$ when summed over all 51 eligible $k$, regardless of the level. Indeed $\sum_k a\ge20$ by `turn_sum`, and by `sum_double` each of $a,b$ reaches two at most once. Thus $\sum_t W_t\ge274428$.

At any level without a grid frame the [local inequality](../lean/Conway99/SquareSyzygySavingLoad.lean) is
```math
 2s_i\le n_i\left(\sum_{j\sim i}n_j-3n_i-20\right).
```
For $n_i<8$ every positive turn forces $b=2$, hence $s_i\le0$. For $8\le n_i<12$ there is no double turn at $i$, so $K_i\le n_i$ and $2s_i\le4n_i\le n_i(5n_i-2K_i-20)$. For $n_i\ge12$ use $s_i+3K_i\le5n_i$ and $2K_i+20\le5n_i$ to get the same result. The estimate on the neighbors follows from the earlier square transfers.

[Projecting the vector of counts](../lean/Conway99/SquareSyzygySavingProjection.lean) onto the negative eigenspace gives
```math
 18W_t\le o_t(o_t-180).
```
If $180\le o_t\le216$ this gives $W_t\le12(o_t-180)$. The same follows above 216 from $W_t\le2o_t$. Thus the [level bound](../lean/Conway99/SquareSyzygySavingLevel.lean) is
```math
 2160+W_t\le48F_t+4o_t+45Q_t.
```
This includes levels with $o_t=0$, since then $F_t\ge45$. It includes levels containing a grid frame by $W_t+5Q_t\le2o_t$, $36\le Q_t\le o_t$ and $o_t\le6F_t$.

Summing gives $2160D\le8141364+1620g_9$. Equivalently [squareSyzygy_flat_saving](../lean/Conway99/SquareSyzygySavingTotal.lean) gives $20D\le75383+15g_9$. Hence $`D\le3863`$. With $L=L_V$ the [three upper tests](../lean/Conway99/SquareSyzygySavingTarget.lean) now read
```math
 99m+L\le53759+C_V,\quad
 98m+L\le53857+\rho_V,\quad
 100m+L\le54849+n+\eta_r .
```
Each of $C_V\le789+L$, $\rho_V\le140+L$ or $n+\eta_r\le250+L$ for one $r$ suffices for $m\le550$.

`lake build +Conway99.SquareSyzygySavingTarget` succeeded. The 30 declarations, including the boundary identity below, used at most the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 16 principal statements.

## A single root defect

For a square $x,u,y,v$ let $U$ be the set of neighbors of its four vertices, excluding the four vertices. There are 44 vertices in $U$. A vector at eigenvalue 3 vanishing on $U$ also vanishes on the square, by the four eigenvector equations. The [boundary identity](../lean/Conway99/SquareSyzygyBoundaryRank.lean) is
```math
 \dim E_{\mathrm{out}}(x,u,y,v)=
 10+\dim\ker(4I+A_{U,U}-2J/11).
```
Here $E_{\mathrm{out}}$ is the space of positive modes supported outside all four closed neighborhoods. The restriction of the positive eigenspace to $U$ has the rank of the principal block of its orthogonal projection. The constant ten is $54-44$.

To bound this dimension, take the three-vertex path $x,u,y$ and let $H$ be its neighbors outside the path. This uses the [connected triples argument](derivations/local_systems.md#an-exclusion-for-all-connected-triples) with a maximum principle. We have $|H|\ge35$. In $G[H]$ [each degree is at most four](../lean/Conway99/SquareSyzygyPathNeighbors.lean), and every vertex of degree four has a neighbor of degree at most three. In fact vertices adjacent to $u$ have degree at most three. For every other vertex the neighbors adjacent to $x,y$ contribute at most three altogether, and those adjacent to $u$ at most one.

Suppose $f$ is supported on $H$ and annihilated by the positive projection. Write $c=(2/11)\sum_i f_i$, taking $c\ge0$ after a possible sign change. Then $4f+Af=c\mathbf1$. For $i\in H$, put $z_i=|f_i-c/8|-c/8$. The [shifted equation](../lean/Conway99/SquareSyzygyThinShift.lean) gives $`4z_i\le\sum_{j\sim i,\,j\in H}z_j`$. A positive maximum requires degree four and the same maximum on every neighbor, which is impossible. Thus $f\ge0$. The three neighborhood sums at $x,u,y$ equal $c$ each and cover the support. Hence $\sum f_i\le3c$, forcing $f=0$.

Evaluation on $H$ therefore has rank $|H|$. The [exterior positive dimension](../lean/Conway99/SquareSyzygyPathModes.lean) is at most 19 on every square, and each row in the shell satisfies the same bound. As $84F_{12}(19)<328$, the [dimension estimates](../lean/Conway99/SquareSyzygyDefectCeiling.lean) are
```math
 \dim\mathcal S_x\le327,\quad \dim\mathcal E\le667,\quad
 C_V\le765+e,\quad 99m+L_V\le54524+e.
```
In particular **$`e\le24+L_V`$ implies** $`m\le550`$. The hypothesis `SquareSyzygyRootRecovery` alone now suffices. It says that on the kernel of the column sums the root table determines the canonical matrices, is signed on the squares and satisfies $BA=3B$. This is open. The weaker inequality on $e$ is also open.

`lake build +Conway99.SquareSyzygyDefectCeiling` succeeded. The 23 further declarations used at most the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 15 principal statements.

## Canonical fields on a triangle

Fix a triangle $i,a,b$. Write $`U=N(i)\setminus\{a,b\}`$ and use the [three matchings](../lean/Conway99/SquareSyzygyAxis.lean) $c\mapsto Lc$, $d\mapsto Rd$, $Rd\mapsto L\sigma d$ from the side at $i$ to the sides at $a,b$, and from the side at $b$ to that at $a$, respectively. For any canonical field $Y\in\mathcal F_V$ let
```math
 \tau(c,d)=(\sigma d,c),\qquad
 H(c,d)=Y_{Rd}(i,Lc)+Y_c(Rd,a)+Y_{L\sigma d}(c,b).
```
A [common function](../lean/Conway99/SquareSyzygyFieldMoves.lean) $f$ on sets of vertices gives the differences $Y_t(j,k)=f(t,j,k)-f(t,u,v)$ for squares $j,u,k,v$ if **either** diagonal lies among the distinct nonneighbors of $t$. Outside the fixed points of $\tau$ the [three differences](../lean/Conway99/SquareSyzygyAxisStep.lean) telescope through the triples
```math
 (i,Lc,Rd),\quad(a,c,Rd),\quad(c,b,L\sigma d),\quad(i,Rc,L\sigma d).
```
Indeed $c\ne d$ suffices for one choice of the three diagonals, $c\ne\sigma d$ for the other. Thus for **every** rational weight $w$ invariant under $\tau$ the [orbit identity](../lean/Conway99/SquareSyzygyAxisBalance.lean) is
```math
 \sum_{c,d}w(c,d)H(c,d)=\sum_{d:\sigma d=d}w(d,d)H(d,d).
```
In particular each nontrivial orbit has total zero. With unit weight, [summing the rows](../lean/Conway99/SquareSyzygyAxisDefect.lean) gives
```math
 \sum_d\big((Y_{Rd}A)_{ia}+(Y_dA)_{ab}+(Y_{L\sigma d}A)_{bi}\big)
 =\sum_{d:\sigma d=d}H(d,d).
```
The sum on the left uses the variables at the exterior vertices. In the reverse direction the normalization on the base triangle gives
```math
 \sum_d\big(Y_b(\sigma d,a)+Y_i(b,L\sigma d)+Y_a(i,Rd)\big)=0 .
```
This is a sum over all twelve labels. It does not remove individual fixed terms of the first identity. These are linear tests on canonical fields. Their rank on independent local extensions and their effect on the root defect $e$ are open.

`lake build +Conway99.SquareSyzygyAxisDefect` succeeded. All 18 declarations used at most the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and the 18 statements.

## The case of thirty triples

Let $g$ be flat and let $W$ be the independent triples without a common neighbor at one fixed value. Suppose $W$ is nonempty and contains no grid frame. Let $S$ be the set of vertices occurring in $W$. Write $A_S,A_{S^c}$ for the two induced adjacency matrices. The [partition alternative](../lean/Conway99/SquareSyzygyMinimalSpectrum.lean) is
```math
 |W|\ge32 \quad\text{or}\quad
 \begin{cases}
 |W|=30,\quad |S|=45,\quad A\mathbf1_S=3\mathbf1_S+5\mathbf1,\\
 \dim\ker(A_S-2I)\ge15,\quad \dim\ker(A_{S^c}+3I)\ge15.
 \end{cases}
```
This does not require the level to be connected. There is no assumption that $S$ contains the third vertex of every triangle on an internal edge.

Here is the structure in the second case. The $n_i$ of the [minimum argument](#the-flat-dimension) sum to 180. Equality in the projection gives [the pointwise equation](../lean/Conway99/SquareSyzygyMinimalLoad.lean) $An=3n+20\mathbf1$ on all vertices. On $S$ the turn estimates leave [only 4 and 12](../lean/Conway99/SquareSyzygyMinimalRows.lean) for $n_i$. For a label of load 4, take its one square $j,u,k,v$. The neighbors of $i$ in $S$ are the four pairs of common neighbors with $j,u,k,v$. Indeed each of the two diagonals gives four transfers, each worth four. An overlap would require a load of twelve, by [the two transfers at the meeting point](../lean/Conway99/SquareSyzygyMinimalLinks.lean), contradicting the neighbor sum of 32. Hence load 4 cannot meet load 12. A label of load 12 would then have neighbor sum 56 divisible by 12, which [rules out that load](../lean/Conway99/SquareSyzygyMinimalLabels.lean). Thus $n=4\mathbf1_S$ and every label of $S$ occurs in two triples.

Join two labels when they occur in a common triple and let $B$ be the adjacency matrix on $S$. The [four neighbors](../lean/Conway99/SquareSyzygyMinimalMates.lean) of $i$ in $B$ are exactly the vertices of the square $j,u,k,v$. For a triple $i,j,k$, the neighbors of $j$ in $B$ are $i,k$ and the two common neighbors of $i,k$ in $G$. Consequently [the operator identity](../lean/Conway99/SquareSyzygyMinimalOperator.lean) is
```math
 B^2=4I+B+A_S.
```
Impose one zero sum on each triple of $W$ on vectors supported in $S$. The [kernel](../lean/Conway99/SquareSyzygyMinimalKernel.lean) has dimension at least $45-30=15$. Each vector $w$ in it satisfies $Bw=-2w$, is centered and [satisfies](../lean/Conway99/SquareSyzygyMinimalModes.lean) $A_S w=2w$ on $S$. Extend by zero. The [transfer](../lean/Conway99/SquareSyzygyMinimalTransfer.lean) $u=Aw-2w$ vanishes on $S$ and satisfies $Au=6w-3u$. This proves both the dimension estimate outside and injectivity. Excluding the partition would exclude thirty, but larger levels and the changing fields would still need control.

`lake build +Conway99.SquareSyzygyMinimalSpectrum` succeeded. The 39 additions passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and the 23 principal statements.

## A forced star complement

Keep the hypotheses of [the case of thirty triples](#the-case-of-thirty-triples). The induced graph on $S$ cannot have eigenvalue 3. Thus $S$ is a star complement for 3. The classical reconstruction statement is [Bell, Cvetković, Rowlinson and Simić, Theorem 1.1](https://bibliotekanauki.pl/articles/744251.pdf#page=2). Our calculation needs a reason why these particular 45 vertices form a star complement.

Let $B$ be the adjacency on the labels obtained from the triples. For every $i\in S$, [exactly two triples](../lean/Conway99/SquareSyzygyMinimalIncidence.lean) contain $i$. They give the [identity](../lean/Conway99/SquareSyzygyMinimalMetric.lean)
```math
 w^\top(B+2I)w=\sum_{T\in W}\left(\sum_{j\in T}w_j\right)^2 .
```
If $A_S w=3w$, put $u=(B-3I)w$. Then $(B+2I)u=w$ and $A_S u=3u$ by $B^2-B-4I=A_S$. Since $B$ is symmetric, [the descent](../lean/Conway99/SquareSyzygyMinimalDescent.lean) gives
```math
 \|u\|^2=\|w\|^2-5u^\top w,\qquad
 u^\top w=\sum_{T\in W}\left(\sum_{j\in T}u_j\right)^2.
```
For $w\ne0$, $u\ne0$ and at least one triple sum of $u$ is nonzero. Starting with an integral multiple of a nonzero rational $w$ would give a [strict descent](../lean/Conway99/SquareSyzygyMinimalLattice.lean) of positive integers.

Every assignment on $S^c$ [extends uniquely](../lean/Conway99/SquareSyzygyMinimalExtension.lean) to a full eigenvector at 3. The eigenvectors at $-4$ [sum to zero on](../lean/Conway99/SquareSyzygyMinimalBasis.lean) $`S`$, are determined by their restriction there and take arbitrary values on any 44 of its vertices. Finally, [`squareSyzygy_minimal_rigid`](../lean/Conway99/SquareSyzygyMinimalReconstruction.lean) says that any second graph on the same vertex type with the same parameters and the same adjacencies incident to $S$ equals the first graph. The second graph need not be supplied with a flat function. This uniqueness is for a specified set of incidences. It does not imply a graph automorphism.

`lake build +Conway99.SquareSyzygyMinimalReconstruction` succeeded. The 27 additional declarations passed `leanchecker-paranoid` and used at most the three standard axioms. A fresh reader checked the compiled definitions and the 20 principal statements.

## Squares outside the root neighborhood

Use only independent triples with no common neighbor. This subsystem has fewer equations and permits local extensions beyond the seven rotations. It does not impose the axis conditions above.

For each vertex $i$ let $\mathcal Q_i$ consist of the unordered pairs of diagonals of squares contained entirely in $D_i$. Let $\mathcal W$ consist of the unordered independent triples without a common neighbor. The [counts](../lean/Conway99/SquareSyzygyExteriorTriples.lean) are
```math
 |\mathcal W|=70686,\qquad |\mathcal Q_i|=1071,\qquad
 \sum_i|\mathcal Q_i|=106029.
```
In fact, fixing $i$ leaves $84\cdot51=4284$ ordered pairs $(j,k)$ for which $`\{i,j,k\}\in\mathcal W`$. Each pair determines the square with diagonals $`\{j,k\}`$ and $`\{u,v\}=N(j)\cap N(k)`$. All four vertices are in $D_i$. The four ordered choices of diagonal have the same square signature.

For each signature choose one representative $(j,k)$ and define [two linear maps](../lean/Conway99/SquareSyzygyExteriorReadings.lean) into $\prod_i\mathbb Q^{\mathcal Q_i}$ by
```math
 (R Y)_{i,jk}=Y_i(j,k),\qquad (T f)_{i,jk}=f(\{i,j,k\})-f(\{i,u,v\}).
```
Here $Y\in M^V$ has an independent matrix at each root and $f\in\mathbb Q^{\mathcal W}$. The equality $RY=Tf$ [holds on representatives exactly when it holds on all choices](../lean/Conway99/SquareSyzygyExteriorCondition.lean). Write $a_i=\dim\ker R_i$ for the nullity of the reading on a single copy of $M$, $D_o=\dim\ker T$, $C_o=\dim(\mathop{\mathrm{im}} R\cap\mathop{\mathrm{im}}T)$ and $L_o$ for the codimension of $\mathop{\mathrm{im}}R+\mathop{\mathrm{im}}T$. These quantities are for this subsystem alone.

The [product kernel](../lean/Conway99/SquareSyzygyExteriorKernel.lean) and [dimension identity](../lean/Conway99/SquareSyzygyExteriorBalance.lean) give
```math
 \boxed{99m+L_o=35343+\sum_i a_i +D_o+C_o}.
```
Every flat $f$ [extends by zero](../lean/Conway99/SquareSyzygyExteriorExtension.lean) to a flat function on the original move graph. For every value attained on $\mathcal W$, the [level inequality](../lean/Conway99/SquareSyzygyExteriorWeights.lean) is $2160+W_t\le12o_t+45Q_t$. Applying it only to these levels preserves the full sums of $o_t,W_t,Q_t$. The [resulting bound](../lean/Conway99/SquareSyzygyExteriorFlat.lean) is
```math
 20D_o\le44583+15g_9,\qquad D_o\le2323.
```
Put $b=\sum_i a_i+C_o$. From the [target inequalities](../lean/Conway99/SquareSyzygyExteriorTargets.lean),
```math
 m\ge450\quad\Longleftrightarrow\quad b+D_o\ge9207+L_o,\qquad
 99m+L_o\le37666+b.
```
Consequently $b\le16882+L_o$ suffices for $m\le550$, and $b\le6883+L_o$ suffices for $m<450$. No estimate on $b$ at either threshold is assumed.

`lake build +Conway99.SquareSyzygyExteriorTargets` succeeded. The 28 declarations use only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and 21 statements.

### Exterior comparisons

A local test restricted the signed square coordinates to the 4400 squares meeting the closed neighborhood of vertex 0 in each of the eight 243-vertex examples. Using `--prime 101` and `--prime 103` gave identical dimensions. With just the mixed equations on nonedges having at least one endpoint in that neighborhood, the nullities were $66,31,11,11,11,11,11,11$ respectively. Imposing all equations left 11 in each case. The code checks that the eleven rotations through 0 span that kernel and verifies the equations on all entries. These are modular calculations for a chosen vertex of each example.

In the Golay model `--exterior` uses the same translation, twist and sign arguments as `--blocks`. At 3001 the changes for the three translation indices had dimensions as follows.

| Translation | Twist | Sign | Flat | Change |
|---|---|---|---:|---:|
| 0 | 0 | 0 | 36 | 3 |
| 0 | 1–4 | 0 | 35 | 2 |
| 0 | 0 | 1 | 25 | 0 |
| 0 | 1–4 | 1 | 24 | 0 |
| 1 | 0 | 0 | 4 | 3 |
| 1 | 1–4 | 0 | 4 | 0 |
| 2 | 0 | 0 | 4 | 4 |
| 2 | 1, 3 | 0 | 0 | 0 |
| 2 | 2 | 0 | 1 | 1 |

The extra changes in the two nonzero translation types show why the earlier bounds for the fully constrained fields cannot simply be substituted for $C_o$. No estimate at 99 vertices follows from the table.

## Sampling the exterior fields

The [field space](../lean/Conway99/SquareSyzygyExteriorFields.lean) is
```math
 \mathcal Y=\{Y\in M^V:\exists f\in\mathbb Q^{\mathcal W},\ RY=Tf\}.
```
The rank of $R$ on $\mathcal Y$ is $C_o$ and its kernel has dimension $\sum_i a_i$. Thus $b=\dim\mathcal Y$ includes all local ambiguities. There is no normalization on $Y_i$.

Read $P_F Y_i(i,\cdot)$ at all roots, with $P_F$ the projector onto adjacency eigenvalue $-4$. Its value at $i$ is zero by the row sum, diagonal and edge equations. The [cost per root](../lean/Conway99/SquareSyzygyExteriorProjection.lean) is at most 43. The kernel $\mathcal K$ consists exactly of families in $\mathcal Y$ for which every $Y_i(i,\cdot)$ has eigenvalue 3 or is zero. With $e_o=\dim\mathcal K$ the [projected bound](../lean/Conway99/SquareSyzygyExteriorRoot.lean) is
```math
 99m+L_o\le41923+e_o .
```
Thus $e_o\le12625+L_o$ suffices for $m\le550$ and $e_o\le2626+L_o$ suffices for $m<450$.

On $\mathcal K$, put $B(Y)_{ij}=Y_i(i,j)$. The [cost](../lean/Conway99/SquareSyzygyExteriorSamples.lean) of any row is at most 40, since it vanishes on the 14 neighbors. Let $r_H$ be the dimension in $\mathcal K$ with $B$ zero on rows in $H$. This gives two [necessary conditions](../lean/Conway99/SquareSyzygyExteriorObstruction.lean).

* $m\ge551$ forces $r_V\ge8666+L_o$.
* $m\ge450$ forces $r_{H^c}\ge27+L_o$ for **every** set $H$ of 34 vertices. Only the rows of $B$ have to vanish outside $H$. The matrices $Y_i$ themselves may be nonzero there, and $B$ could even vanish everywhere.

For $n$ arbitrary rational label weights $w_1,\ldots,w_n$, read the $n$ matrices
```math
 \mathcal P_w(Y)_j=\sum_i w_j(i)Y_i\in M
```
on $\mathcal K$. Write $\eta(w)$ for the nullity. The [bound](../lean/Conway99/SquareSyzygyExteriorProbe.lean) and [sufficient conditions](../lean/Conway99/SquareSyzygyExteriorLimits.lean) are
```math
 99m+L_o\le41923+n m+\eta(w).
```

| Weights | Additional hypothesis | Conclusion |
|---:|---|---|
| 22 | $\eta(w)\le503+L_o$ | $m\le550$ |
| 5 | $\eta(w)\le376+L_o$ | $m<450$ |
| 1 | Injective weighted sum | $m\le427$ |

There is a [restriction on a maximal rank choice](../lean/Conway99/SquareSyzygyExteriorPencil.lean). If $Y\in\ker\mathcal P_w$, for every root $i$ and every output slot $j$ there is $Z\in\mathcal K$ for which $\mathcal P_w(Z)$ equals $Y_i$ in that slot and zero in every other slot. This follows by perturbing just one coefficient in the linear family. A proof of one of the displayed nullity bounds at order 99 remains open.

`lake build +Conway99.SquareSyzygyExteriorPencil` succeeded. The 30 declarations use only the three standard axioms and passed `leanchecker-paranoid`. A fresh reader checked the compiled definitions and 25 statements.

### Weighted comparison

In the 243-vertex Golay model the code chooses a basis of changes in each tested sector, normalizes it, then adds independent rotations at the root before imposing the projected root condition. In this model that condition is $A Y_i(i,\cdot)=4Y_i(i,\cdot)$. At translation 0 the five even sectors contribute $3,2,2,2,2$ directions. For translations 1 and 2, twist zero contributes one each. The additional twist 2 at translation 2 contributes zero. Transport by the root stabilizer produces $11+132+110=253$ columns. Every one has $\sum_i Y_i=0$.

Take prefixes of $(0,1,2,3,5,11,23)$ in the program's vertex indexing. The root column of the table below uses all entries of the indicated root rows. For matrix readings only, take every seventeenth square in the program's fixed order. The weighted column reads **one** sum $\sum_{j=1}^t jY_{x_j}$ on those squares. The last column reads all $t$ matrices separately on the same squares. A rank of 253 on sampled coordinates gives injectivity on these columns. A smaller sampled rank is just a lower bound for the full reading.

The ranks agreed at 3001 and 1801.

| Prefix length | Root rows | One weighted sum | Separate matrices |
|---:|---:|---:|---:|
| 1 | 110 | 231 | 231 |
| 2 | 199 | 250 | 251 |
| 3 | 227 | 250 | 251 |
| 5 | 250 | 253 | 253 |
| 7 | 253 | 253 | 253 |

In particular the single reading $Y_0+2Y_1+3Y_2+4Y_3+5Y_5$ distinguished all 253 tested columns at both primes. This is a calculation on the Golay example. It does not assert completeness of the tested families or a rank statement over $\mathbb Q$ for a hypothetical graph.
