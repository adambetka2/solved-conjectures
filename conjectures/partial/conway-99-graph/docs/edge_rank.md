# Rank with edge weights

## Statement on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean) unchanged. For every finite simple graph with Mathlib parameters $99,14,1,2$ and no symmetry assumption, let $m$ be the dimension over $\mathbb Q$ of the [square space](square_correspondence.md). The theorems [`prism_upper`](../lean/Conway99/ExactMoment.lean), [`thin_upper`](../lean/Conway99/ThinRank.lean), [`star_upper`](../lean/Conway99/StarRank.lean) and [`prism_star_upper`](../lean/Conway99/PrismTrim.lean) give
$$
m\le861,\qquad m\le790,\qquad m\le766,\qquad m\le760 .
$$
The previous bound was [865](joint_trace.md). With the lower bound of [the edge gap](edge_gap.md) the interval is $288\le m\le760$. It is compatible with existence. By [the value of $m$](square_value.md) a contradiction from this dimension needs $m\le286$, and no bound near 300 is proved here.

## Prisms in the second moment

Let $A$ be the adjacency matrix and $L(X)=AX+XA+X$. Let $P$ be the orthogonal projection, for the entrywise inner product, of all rational matrices onto the symmetric matrices that vanish on the diagonal and on edges and take opposite values on the two diagonals of every square. Put $Z(X)=P(A(PX)A)$ as in [the two-endpoint calculation](diagonal_moves.md). Traces are over the space of all rational $99\times99$ matrices. That calculation dropped two nonnegative terms at each ordered pair of opposite corners. One counts the tips over the two sides of the square that are not joined. The other is the same count with the square and its image exchanged, so both have the same total. A square with $\varepsilon$ prisms on it has $2-\varepsilon$ unjoined pairs of tips. Summing over the 8316 ordered nonedges gives
$$
\operatorname{tr}Z^2\le232848+3p\le235404
$$
where $p\le852$ is the number of prisms. This is `prism_moment_bound`. The [joint rank test](joint_trace.md) with $(f,g,l,z)=(3,1,120,57)$ gives 861.

## Edge weights

The approach of [the edge extension](edge_extension.md) had been set aside before a bound was proved. It is completed here in a different form.

Call a symmetric matrix $B$ supported on edges thin if its row sums and its sums over triangles vanish. Thin matrices form a space of dimension 364. Let $W_B$ be the [section](../lean/Conway99/EdgeSection.lean) and $S(B)=\partial W_B=[A,W_B]-B$. Let $K=f(Z+12P)+gT+lD$ be the operator of the joint test. It vanishes on the square space. Since $L([A,W_B])=0$ and $W_B\mathbf1=0$,
$$
K S(B)=-f\,P(ABA),\qquad \langle S(B),K S(C)\rangle=f\big(12\langle B,C\rangle+\langle B,ACA\rangle\big).
$$
On thin weights $\langle B,ACA\rangle=\langle B,(H-1)C\rangle$, where $H$ sums over the twelve opposite edges. Thus $K$ is small on the image of $S$ compared with its average, and rescaling that image makes the rank estimate sharper.

For a self-adjoint $K$, any $S$ and $t\ge0$, the operator $K(1+tSS^*)$ is self-adjoint for the positive form $\langle X,(1+tSS^*)Y\rangle$ and its range lies in the range of $K$. The theorem [`weighted_rank`](../lean/Conway99/EntryTrace.lean) is
$$
2z\big(\operatorname{tr}K+t\operatorname{tr}S^*KS\big)-\big(\operatorname{tr}K^2+2t\|KS\|^2+t^2\operatorname{tr}(S^*KS)^2\big)\le z^2\operatorname{rank}K .
$$

## The three traces

The [projection onto thin weights](../lean/Conway99/ThinProjection.lean) is $\Theta=Q-Q\,e\,q\,\ell\,Q$. Here $Q$ removes the average over each triangle, $\ell$ takes row sums, $e(g)_{ij}=g_i+g_j$ and $q=\tfrac3{11}E+\tfrac16F$. Its trace is $462-98=364$.

* For a square with impulse $d$, the entries of $AdA$ on edges have squares summing to at most 104. At most eight triangles carry two entries of opposite sign, and none carries two of the same sign. Hence [$\|Q(AdA)\|^2\le80$](../lean/Conway99/ImpulseTrim.lean), which gives $\|KS\|^2\le41580f^2$.
* Removing triangle averages from the twelve opposite edges gives [$\|QH\|^2\le5544$](../lean/Conway99/OppositeTrace.lean).
* For opposite edges $xy$ and $ab$ with third vertices $z$ and $c$, the matching entry of the vertex correction is at most $1/198$, with equality when $zc$ is an edge. There are $1386\cdot12$ ordered pairs, so $\operatorname{tr}(\Theta H)\ge-84$.

With $h=\operatorname{tr}(\Theta H)$ these give $\operatorname{tr}S^*KS=f(4004+h)$ and $\operatorname{tr}(S^*KS)^2\le f^2(49588+22h)$. Taking $(f,g,l,t,z)=(2,1,81,\tfrac{17}{20},42)$ forces $2079-m\ge1289$.

## Vertex stars

For a vector $f$ with $Af=-4f$ let $S_f=Q\,e(f)$, the trimmed edge weight of $f$, and let $B_f$ be its [potential](../lean/Conway99/VertexAction.lean) in the image of $P$. The commutator of $A$ with the slope of $f$ is $B_f-\tfrac32S_f-18\operatorname{diag}f$, and this expresses $AB_fA$ through $AS_fA$. The [identities](../lean/Conway99/StarPart.lean) are
$$
\langle S_f,AB_fA\rangle=954|f|^2+\tfrac32\langle S_f,HS_f\rangle,\qquad
\langle B_f,AB_fA\rangle=-19629|f|^2+\tfrac94\langle S_f,HS_f\rangle .
$$
Summed over the columns of the projection onto the eigenspace of $-4$, the term with $H$ lies between $-1584$ and $-528$. Two estimates follow. The trace of $Z$ on the 44 negative directions is at most $-\tfrac{8008}5$ by [`layer_trace`](../lean/Conway99/StarPart.lean). The part of $\|KS\|^2$ carried by the vertex correction $Qeq\ell Q$ is at least $5500f^2$ by [`starPart_norm`](../lean/Conway99/StarRank.lean), so the thin part is at most $36080f^2$. With $(f,g,l,t,z)=(4,2,163,\tfrac{19}{20},83)$ this gives 766.

## Prisms against prisms

A prism having the square as a face joins two tips by an edge on which both diagonals act, and the two contributions cancel. Each such prism lowers the estimate of $\|Q(AdA)\|^2$ by $\tfrac83$. Summing over all squares gives $\|QAPA\|^2\le41580-2p$, which is [`sandwich_prism`](../lean/Conway99/PrismTrim.lean). The second moment grows by $3p$. At the weight used here the gain is larger than the loss, so the worst case is $p=0$. With $(f,g,l,t,z)=(6,3,244,\tfrac{19}{20},\tfrac{622}5)$ this gives 760.

## Where this test stops

An earlier version of this note put the limit of the test near 768. That was wrong, since it used neither the cancellation above nor the exact size of $\|KS\|^2$ on thin weights. All numbers in this section are floating-point estimates outside Lean.

* With the estimates known here for the remaining losses the test should reach about 745.
* With every count of second order at its expected value it would give about 700 to 710. On thin weights $\Theta APA\Theta=\tfrac12(155+H-(H-1)^2-\Theta A\sigma A\Theta)$, where $\sigma$ exchanges the two diagonals of each square and $A$ acts on both sides. The trace is then near 26000 instead of 36080, but the known worst cases of the last term do not show this.
* Adding the square of the contact operator, or weighting $P L\Pi L P$ separately for the projection $\Pi$ onto matrices equal on diagonals, changes the result by about 1.
* These counts do not exclude $K^2=cK$ away from the edge and vertex directions, and that case alone allows a value near 700. Every further gain needs traces with three factors $\sigma$, the first being the number of closed chains of three squares. The bounds found for it are too weak by a large factor.
* In a random model with the same dimensions, the exact traces up to order 4, 6 and 8 give about 572, 465 and 410. After eliminating the edge directions, the analogous values on the known graph with 243 vertices, scaled to 2079, are 654, 488, 427 and 413 at degrees 1 to 4, and its true value scales to 411.

## Verification

Run `lake build +Conway99.ThinRank` from the repository root. The theorem `thin_bounds` states $288\le m\le790$ and $57\le\dim P_c\le559$ for the [primitive space](square_correspondence.md#testing-lifts-from-edge-weights) of any triangle ordering $c$. The axiom lists of the twelve statements below contain only `propext`, `Classical.choice` and `Quot.sound`. Their joint export, together with the six statements of [SquareValue](../lean/Conway99/SquareValue.lean), passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated `prism_moment_bound`, `prism_upper`, `thin_upper` and `weighted_rank` and found that they match the descriptions above.

```sh
roots=(prism_moment_bound prism_square_moment prism_upper weighted_rank thin_trace impulse_trim
  sandwich_trim opposite_norm thin_opposite thin_rank_test thin_upper thin_bounds)
export_path=$(mktemp)
lake env leanexport Conway99.ThinRank -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
```

For the later bounds run `lake build +Conway99.PrismTrim`. The statements `layer_trace`, `starPart_norm`, `star_upper`, `prism_trim`, `sandwich_prism`, `edge_rank_test` and `prism_star_upper` use the same three axioms, and their joint export passed `leanchecker-paranoid --from-export`. A second reader who had not seen the proofs translated them, found that they match this description, and proved in Lean that membership in `squareSpace` is equivalent to the five conditions of its definition in words. The second identity above is stated in Lean for vectors with $\ell(B_f)=-135f$, which holds for the columns used.

The modules are [ExactMoment](../lean/Conway99/ExactMoment.lean), [EntryTrace](../lean/Conway99/EntryTrace.lean), [ThinProjection](../lean/Conway99/ThinProjection.lean), [ImpulseTrim](../lean/Conway99/ImpulseTrim.lean), [OppositeTrace](../lean/Conway99/OppositeTrace.lean), [ThinRank](../lean/Conway99/ThinRank.lean), [StarPart](../lean/Conway99/StarPart.lean), [StarRank](../lean/Conway99/StarRank.lean) and [PrismTrim](../lean/Conway99/PrismTrim.lean). They are built through the `Conway99.+` glob and are not yet listed in [Conway99.lean](../lean/Conway99.lean), [Audit.lean](../lean/Conway99/Audit.lean) or [PROOF.md](../PROOF.md), which other work was editing. No search of prior work was made for this estimate, so priority is unchecked.
