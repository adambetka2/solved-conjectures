# Frankl's union-closed sets conjecture

For a finite family $F$ of distinct sets containing a nonempty member, suppose $A\cup B\in F$ whenever $A,B\in F$. The target is the existence of an element $x$ with
$$2\left|\{A\in F:x\in A\}\right|\ge |F|.$$
The empty set can belong to $F$. No separation assumption is made. The ground type is arbitrary. In particular this covers the finite ground sets of [Bruhn and Schaudt](https://arxiv.org/pdf/1309.3297#page=1). Even with infinite members one can retain a witness to nonemptiness and a distinguishing coordinate for each pair of members.

[ProofAtlas 500](https://www.proofatlas.ai/open-problems/#problem-frankl-union-closed-sets-conjecture) ranks this question 279 and the [Famous 100](https://www.proofatlas.ai/open-problems/famous/#problem-frankl-union-closed-sets-conjecture) ranks it 38 in the editions checked on 29 December 2026. These list the problem as open. The [December resampling argument](https://hexagonmath.org/pdf/2612.01607v1) reports a lower bound above 0.40168. The gap to one half remains. Full power sets attain one half, so a proof determines the optimal universal frequency.

## Proposed argument

Project away one coordinate. The fibers have one or two members. Retain their multiplicities when lifting every frequency from the image. Compare the residuals of the resulting counting identities at different coordinates, using the fact that unions must commute with every projection. Look for an incompatibility between all frequencies being below half and the simultaneous conditions on the double fibers of a minimal counterexample. The comparison is motivated by the formal adjoint in [metric inversion](../../../solved/gromov-42-infinitesimal-inversion/PROOF.md), the obstruction in [controlled curvature](../../../solved/gromov-3a-controlled-curvature/PROOF.md), the conditional projections in the [Wilson square argument](../../../../yang-mills/proofs/square-gap/PROOF.md) and the [DP coloring expansion](../../../solved/kaul-mudrock-dp-coloring/PROOF.md). These papers do not supply a theorem implying this conjecture.

## Lean lock

[Frankl.Conjecture](../lean/Frankl/Statement.lean) quantifies over a type and a finset of subsets. Mathlib's `SupClosed` specializes to pairwise union closure. The cardinality on the right counts each containing member once. The statement compiled with `lake build Frankl`. Its SHA-256 at the independent statement audit was `d3d5cc8f788ef8f71805a283f95a5ec9dcdb0cd66dd80301fd42076ad636fa95`. The reviewer saw only the statement, definitions and sources. The empty family and the family consisting solely of the empty set are excluded by the nonempty-member hypothesis. No integrality convention for odd cardinality is needed.

## Projection inequality

Working in the complementary intersection-closed system, put $D\wedge Z=\{A\cap R:A\in D,R\in Z\}$. For a fixed finite coordinate set $W$ and nonempty finite families $D,Z$ of finite sets, take independent uniform $A\in D,R\in Z$. Suppose $D$ is intersection-closed and each coordinate in $(\bigcup D)\setminus W$ occurs in at least half the rows of $Z$. The proposed auxiliary inequality is

$$\log_2 |D\wedge Z|\ \ge\ \tfrac12\log_2|D|+\mathbb E|A\cap W|+H(R\cap W)-|W|.$$

Use a compression of the masks to count distinct projections. Compress $D$ only outside $W$ and control its sections using disjoint intervals as in [Bruhn and Schaudt, Lemmas 27–29](https://arxiv.org/pdf/1309.3297#page=23). Count each section with a squared shadow size, using half coverage of the remaining coordinates to bound the sum. This is an auxiliary target. An arbitrary counterexample need not have an independent family of fair bits on a chosen set of coordinates.

## Equal sections

Call a nonempty union-closed family tight if all degrees are at most half the family size. A block cube contains the empty set, is balanced on its ground and contains a collection of pairwise disjoint nonempty members covering the ground, with the family size equal to two to the power of the collection size. By closure these are all unions of subcollections.

Select a smallest tight family which is not a block cube, if one exists. Prove that the family has a point of degree exactly half and that at any such point each of the two sections contains a point of degree strictly above half its own size. The sections are obtained by fixing the point to be absent or present, omitting it afterwards. The two points above half must be different. The intended comparison also asks what follows for ordered compressions of the two complementary sections. This uses the notion of tightness in [Long](https://hexagonmath.org/pdf/2612.06957v1#page=1). A counterexample to the original conjecture supplies a tight family which is not a block cube.

If one section is a block cube, the other is closed under adjoining each of its blocks. Encode the parts missing from the blocks, keeping the exterior fixed. These encodings form a downset. Use the upper bound on the average size of a member of a downset to constrain how many different exteriors can occur.

## Products of subfamilies

For a fixed nonempty finite union-closed family $F$ of finite sets write $\mathcal B$ for the nonempty union-closed subfamilies of $F$. For $A,B\in\mathcal B$ put $A\vee B=\{a\cup b:a\in A,b\in B\}$ and

$$K(A,B)=|A||B|\left(2\log|A\vee B|-\log |A|-\log|B|\right).$$

Use coefficients $w_A\ge0$ satisfying $\sum_{A\ni a} w_A=1$ for every $a\in F$. The quadratic expression is $Q(w)=\sum_{A,B\in\mathcal B}w_Aw_BK(A,B)$. The target reduction is that any counterexample has a minimum with $Q(w)<0$ and at this minimum the linear functional with coefficients $\sum_B w_B K(A,B)$ cannot decrease under any feasible replacement, including splitting a positive block into two union-closed parts. Test when that inequality must be strict. The initial negative test uses the two fibres at a used point as in [Long, Lemmas 2 and 3](https://hexagonmath.org/pdf/2612.06645v2#page=2). The minimization keeps the full distribution on rows, allowing overlapping subfamilies.

The goal is to rule out the joint conditions imposed by all replacements. Nonnegativity of the quadratic expression for every family would be false. Even a single point occurring in fewer than half the rows gives a negative test.

For any point $i$ varying within some block of positive weight at the minimum, ask whether the total mass $\sum_{A:i\in\bigcup A}|A| w_A$ must strictly exceed $|F|/2$. This uses the weights of whole blocks. The actual occurrence count is $\sum_A w_A d_A(i)=d_F(i)$, which would be strictly below $|F|/2$ in a counterexample.

## Simultaneous refinements

For every finite nonempty union-closed family $F$ of $m$ finite sets, and $W\subseteq V=\bigcup F$, write $D_A(W)=\{B\in F:B\cap W=A\cap W\}$. Define

$$L(W)=\sum_{A\in F}\log|D_A(W)|,\qquad
M(W)=\sum_{A,B\in F}\log|D_A(W)\vee D_B(W)|,\qquad
\Phi(W)=M(W)-m L(W).$$

Select an inclusion-maximal minimizer of $\Phi$ over subsets of $V$. If $F$ violates the conjecture, the intended obstruction is a nonempty proper $W$ such that for every $W\subsetneq S\subseteq V$,

$$0<M(W)-M(S)<m\left(L(W)-L(S)\right).$$

In particular each remaining point has a fibre where it varies. Ask whether each must also have a varying fibre where some row lacks a partner differing only at that point. With all partners available the information lost under refinement is fixed, and the loss for a pair of fibres follows from their two types of endpoints. The comparison uses the unaltered frequencies on $F$. It refines all fibres along the same coordinates simultaneously.

For each pair of coarse fibres $D,E$, ask what information from the two finer traces can be recovered from the union. For any statistic of the fine pair which is a function of its output in $D\vee E$, the mean log loss for this pair of fibres should dominate the entropy of that statistic. In particular take the two traces on $S\setminus\bigcup E$ and $S\setminus\bigcup D$ respectively. The two labels are independent for uniform sampling in $D\times E$. This yields a simultaneous restriction on the information retained on all subsets of the remaining coordinates after masking by the grounds of random fibres.

A stronger test allows two disjoint sets $P,Q\subseteq S$ with $E$ stable under simultaneous removal of $P$ and $D$ stable under simultaneous removal of $Q$. For fixed fine labels send $L\in D,M\in E$ to $(L\setminus Q)\cup(M\setminus P)$. The original union is recovered by adjoining the erasures, which are fixed on these labels. Can the resulting bound $H_D(P)+H_E(Q)$ force an obstruction at every singleton refinement?

For each nonempty $T\subseteq V\setminus W$ compare the number of rows whose whole fibre avoids $T$ with the number whose fibre contains a row whose deletion of $T$ leaves $F$. The first count should be strictly smaller. To see the proposed comparison, let $r(D)=2$ for a fibre avoiding $T$, $1$ for any other fibre stable under removal of $T$, and $0$ otherwise. On each pair of fibres aim to lower-bound twice the mean loss by $r(E)H_D(T)+r(D)H_E(T)$.
