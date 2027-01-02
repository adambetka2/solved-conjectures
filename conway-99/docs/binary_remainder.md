# The remainder modulo 2

## Question on 30 December 2026

Keep the [locked statement](../lean/Conway99/MathlibStatement.lean) unchanged and let $m$ be the dimension of the [square space](square_correspondence.md) of a graph with parameters $99,14,1,2$. The note on [tests with one eigenspace](block_tests.md) proves $m\le594+z$ without traces. Here $z$ is the dimension of the space $Z$ of symmetric rational matrices $X$ with $XA=3X$ and equal entries on the two diagonals of every 4-cycle. The request was a bound for $z$. The ceiling in Lean is now $m\le716$, so $z\le121$ would improve it.

**No such bound is proved.** What is proved is that at most 54 dimensions of $Z$ can come from the diagonal, and that the rest is controlled by a smaller space over the field with two elements. Its dimension is called $q$ below. Nothing below 716 follows until $q\le67$ is known.

## The reduction

Let $Q$ be the space of symmetric matrices $X$ over $\mathbb F_2$ with zero diagonal, $XA=X$, and equal entries on the two diagonals of every 4-cycle. Put $q=\dim Q$. Then

$$
z\le54+q,\qquad m\le648+q .
$$

**Proof.** The eigenvalue 3 is odd. A rational space has at most the dimension of any space over $\mathbb F_2$ which contains the residues of its integral points. So $z$ is at most the dimension of the symmetric $X$ over $\mathbb F_2$ with $XA=X$ and the condition on 4-cycles. For such $X$ also $AX=X$, hence $X=AXA$ and
```math
X_{ii}=\sum_{a,b\sim i}X_{ab}=\sum_{a\sim i}X_{aa},
```
because the terms with $a\ne b$ cancel in pairs. The diagonal is therefore a vector fixed by $A$. Those vectors form the image of $A$, since $A^2=A$ modulo 2, and the image has dimension 54. The matrices with zero diagonal form $Q$.

The matrix $A$ itself lies in $Q$, so $q\ge1$. This route cannot give less than 649, even if everything about $Q$ were known. To go further one needs the [version with a subspace](block_tests.md#the-inequality) $`T`$ of the other eigenspace.

## Verified statements

[BinaryRemainder](../lean/Conway99/BinaryRemainder.lean), for every graph with `G.IsSRGWith 99 14 1 2`:

| Theorem | Statement | Extra hypothesis |
| --- | --- | --- |
| `remainder_binary` | $z\le54+q$ | none |
| `binary_ceiling` | $m\le648+q$ | none |
| `adjacency_alternating` | $A\in Q$ | none |
| `idempotent_dimension` | $q\le27$ | $X^2=X$ for every $X\in Q$ |
| `idempotent_ceiling` | $m\le675$ | $X^2=X$ for every $X\in Q$ |

**Proof of the last two.** If $X^2=X$ holds on the whole space then its members commute. Some vector $v$ is killed by no nonzero member. To find it, take $v$ killed by as few members as possible. If $Xv=0$ with $X\ne0$, choose $w$ with $Xw\ne0$ and replace $v$ by $v+Xw$. The vectors $Xv$ then form a space of dimension $q$ in the image of $A$, and any two of them are orthogonal. The form on the image is nondegenerate of dimension 54, so $q\le27$.

## The product law

The hypothesis $X^2=X$ was found by computation and **is not proved**. It holds for every member of $Q$ in all nine known graphs of this kind. For the graphs with 243 vertices the odd eigenvalue is $-5$ and the image of $A$ has dimension 110.

| Graph | $\dim$ with diagonal | $q$ | Shared translations |
| --- | ---: | ---: | ---: |
| rook | 6 | 2 | 1 |
| G1 | 121 | 11 | 243 |
| G2 | 5 | 2 | 3 |
| G3 | 3 | 2 | 27 |
| G4 | 8 | 6 | 81 |
| G5 | 7 | 7 | 27 |
| G6 | 2 | 2 | 27 |
| G7 | 1 | 1 | 27 |
| G8 | 2 | 2 | 27 |

The last column counts the listed translations that fix every member of $Q$. In all nine graphs $q\le k/2$, where $k$ is the degree. If this held at 99 vertices it would give $q\le7$ and $m\le655$.

A sharper form also holds in all nine. Fix an edge $ia$ and let $b$ run over the other neighbors of $i$ outside the triangle on $ia$. For any family of members of $Q$, each combination of values $X_{ab}$ occurs for an even number of $b$.

Reasons to trust the law:

* In G2 to G8 the symmetries do not force it. Of 40 random symmetric matrices with zero diagonal and $XA=X$ which share the listed translations, none satisfied $X^2=X$. In G1 and the rook graph the symmetries may explain it.

Reasons to doubt it:

* All eight graphs with 243 vertices are built from the group $\mathbb F_3^4$. If the vertices form a group $\mathbb F_3^d$ and $X_{ij}$ depends only on $j-i$, the law follows from the substitution $k\mapsto i+j-k$, which pairs the terms of $(X^2)_{ij}$ and fixes one of them. The law may be a trace of that construction.
* It fails when some nonadjacent pairs lie in no 4-cycle. This was seen in the Hamming graphs on 27 and 81 vertices and in two quotients of larger ones.
* It is not a local rule. In G1, G5 and G7 the squares were added in order of distance from one vertex. With 5800 squares the space still had dimension 206 to 249 and the law failed at that vertex. It held only once the space had shrunk to $Q$.
* A linear search over about 11300 expressions, built from $A$, $X$ and $XA-X$ by products, entrywise products and the exchange of diagonals, found no identity that would prove it.

The scripts for the last three points were not kept.

## The step that is open

Bound $q$ by 67 for every graph with parameters $99,14,1,2$. The space of all symmetric $X$ over $\mathbb F_2$ with zero diagonal and $XA=X$ has dimension 1431, and there are 2079 squares. So 1364 independent conditions are needed. The squares meeting one closed neighborhood number 1008, which is already too few. At 243 vertices there are 4400 such squares, and they give 4389 independent conditions in G5 and G7 but 4346 in G1. The squares at further neighborhoods are needed, and no proof is known that enough of them are independent.

## A search for any bound below 723

On 30 December 2026 the request was widened to any proved bound below 723, by any method. **None was found.** The routes and the point where each one stops are these.

**Binary rank.** By [`square_rank`](../lean/Conway99/ParityRank.lean), $2m+r\le1968$ for the binary rank $r$ of the [turning equations](boundary_turns.md). So $r\ge524$ gives $m\le722$. The squares meeting a closed neighborhood $N[x]$ number 1008, and the perimeters of edges there span at most 174 dimensions of dependencies. In the eight graphs with 243 vertices the only other dependency at such a neighborhood is [one vector](boundary_turns.md#fixed-examples-on-243-vertices). The same statement at 99 vertices would give $r\ge833$ and $m\le567$. For $m\le722$ it is enough that at one vertex the other dependencies have dimension at most 310.

* Most of this rank comes from the squares that avoid $N[x]$. In G1, G4, G5 and G7 the equations at those squares alone have rank 3750 of the full 3949.
* The known graphs are weak evidence. There 8965 such equations meet a rank of 3750. At 99 vertices 1071 equations would have to reach a rank of 762.
* Clearing one vertex at a time loses too much. Every later vertex can meet only squares that avoid the earlier neighborhoods. A rough count on paper puts this method near rank 300, and 180 is [the most possible at a triangle](derivations/binary_tests.md#binary-equations-on-a-triangle).

**Two moments of a trace.** Put the smallest conceivable values into the [ring estimate](rank_barrier.md#ring-estimate) at zero prisms and coincidences. Replacing the bound for the cross term $C$ by 28000 gives about 697, and improving $C$, $L$ and $D$ together gives about 670. Each replacement needs an upper bound for a count of overlapping squares that is close to its average, and none is known.

**The square of the contact operator.** Let $T$ be the compression of $X\mapsto AX+XA+X$ to the matrices with opposite signs on square diagonals, and $Z$ that of $X\mapsto AXA$. Then $T^2$ also kills the square space, so it can be added to the rank test. On matrices with zero row sums $2(Z+12)+T=T^2+B^*B$, where $B$ maps to the matrices with equal diagonals. The first-order gain depends only on $\zeta=\mathop{\mathrm{tr}}(ZT^2)/2079$. This is a sum of local counts around one square, with no long chains.

* On paper $\zeta=13.5$ when no prisms or cubes are present. A prism on a square adds about 12, and a 6-cycle at one of its diagonals adds $\tfrac34$. Two further counts of either sign were not bounded. The same formula gives $109.5$ at degree 22 before these corrections, and the measured mean in G7 is about 128.
* The forecast shows no gain when $\zeta$ is near 17.5. At the worst points of the [ring inequalities](archive/ring_patterns.md#what-remains) without prisms, the cubes bring $\zeta$ to about 17. So $T^2$ does not lower 723 there, although it gains 65 to 135 dimensions in the graphs with 243 vertices.
* The next trace on the edge directions has the same problem. Its ratio is near 20 in G5 and G7, where the Cauchy inequality guarantees 11. Testing against the available local vectors recovered almost none of the difference.

**A smaller gain.** The [star square](archive/ring_patterns.md#what-remains) needs squares with defects. At a root $x$ write a site as a pair of neighbors $ab$, and let $n(p,q)$ count the labels of $p$ whose mate is a label of $q$. A square $p,q$ with other diagonal $k,l$ has no defect at $x$ exactly when $n(p,q)=n(k,l)$. On paper about 10 to 20 defects among the 1071 squares at each root would lower the bound by about one. No argument was found that excludes roots with fewer. This route would give 722 and not much less.

## Checks

```sh
lake build +Conway99.BinaryRemainder
```

The five theorems use only `propext`, `Classical.choice` and `Quot.sound`. A `leanexport` replay with `leanchecker-paranoid --from-export` accepted them. A reader who had not seen the proofs translated the statements back and found the meaning given here. The reader pointed out that the last two are conditional, and their names were changed to say so. The table is an exact computation over $\mathbb F_2$ outside Lean. No search of prior work was made.
