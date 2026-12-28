# Priority and scope of Gromov 42

Literature check on 28 December 2026 for [the proof](../PROOF.md) at commit `b277f821`.

## What the sources establish

* **1985.** [Gromov, pp. 132–133](https://numdam.org/item/AST_1985__S131__129_0.pdf#page=5) asks for a generic submersion with infinite-dimensional fibres for Euclidean immersions above the dimension of symmetric forms. This is a precursor. Submersion in a chosen infinite-dimensional category requires its own definition.
* **2015 manuscript.** [Gromov, §3.6.2, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=41) asks for a differential right inverse of the linearization, differential also in the base map. The target carries a pseudo-Riemannian metric. The separate question numbered 42 on p. 43 asks for a general classification of differential operators.
* **2019.** [De Leo, §6, Theorem 7](https://archive.intlpress.com/site/pub/files/_fulltext/journals/ajm/2019/0023/0006/AJM-2019-0023-0006-a002.pdf#page=11) treats Euclidean targets in a restricted dimension range on a class of full second-rank maps. The title alone can give the impression that the whole conjecture was settled.
* **14–15 December 2026.** The [Euclidean proof](https://github.com/adambetka2/solved-conjectures/blob/1e162da5217fb8ac376a27d08eb673cbc278f04c/77-microflexibility/Gromov/Micro.lean#L100) and [description of the adjoint and codimension argument](https://github.com/adambetka2/solved-conjectures/blob/1e162da5217fb8ac376a27d08eb673cbc278f04c/77-microflexibility/README.md) occur in commit `1e162da5`, dated 14 December. It is an ancestor of `507fc584`, the base of [PR 1](https://github.com/adambetka2/solved-conjectures/pull/1), merged on 15 December. The PR adds a curved case and conditional nonlinear results. This chronology documents repository history. The date at which the repository became public is unverified.
* **21 December 2026.** [Xiyu Hu, Theorem 1.1](https://hexagonmath.org/pdf/2612.05247v2#page=4) gives the full strict dimension range for closed sources and Euclidean targets, and a smooth tame local section. The [posting](https://hexagonmath.org/2612.05247v2) overlaps the Euclidean work. Both arguments recover adjoint data by differentiating measurements and raise the codimension of the exceptional set. The dates do not establish who first conceived these ideas or who knew of the other work.
* **28 December 2026.** The [all-dimensions proof](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/InfinitesimalInversion.lean) treats every fixed smooth nondegenerate target metric of any signature and every positive source dimension with $q>n(n+1)/2$. The [Whitney version](whitney_inversion.md) includes noncompact sources, dimension zero and empty manifolds.

## Distinct mathematical contribution

For a fixed target metric one cannot count changes in its connection as independent variations of the map. The proof finds $n+1$ independent conditions using positive-order map jets alone. At a fixed map value these variations leave the prescribed connection jets unchanged. The [exclusion of a bad prime](../../../partial/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Tools/FrameSymbol.lean) closes the argument even when the remaining differential system has finite rank. This is the main distinction from the flat problem.

No earlier proof of the full smooth pseudo-Riemannian statement was located. The search covered the source papers and their citation records in OpenAlex and Semantic Scholar, arXiv, Hexagon, the [OpenAI catalogue](https://github.com/openai/math/blob/5fb5af031f96140e0879663415a68e2969072960/CONTENTS.md), and public problem and formalization indexes. Index coverage is incomplete. In particular, some registry searches were limited to recent entries or indexed pages. An absolute first-publication claim would require further evidence.

## Consequences and limits

For $n>0$, combining `Gromov.Unification.necessary42` with `Gromov.Curved.case42` gives the exact threshold for the statement quantified over all manifolds and metrics. Necessity follows by choosing a Euclidean target. This does not decide every individual curved target at equality.

Applying [`Gromov.Freedom.curved`](../../../partial/gromov-77-multiplicity/lean/Gromov/Freedom/Threshold.lean#L71) removes its inversion hypothesis throughout the strict range. On a generic set one can splice local linearized solutions into global ones. At each point the dimension of the space of localized infinitesimal bending jets, divided by $k^n$ for a rectangular truncation of side $k$, tends to $q-n(n+1)/2$. These are compositions of existing theorems.

The nonlinear lifting statement keeps the induced metric fixed and extends local solution deformations for short time. [Conjecture 21](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16) asks for lifting a changing metric over the full homotopy through free maps. Establishing continuation and maintaining freeness require additional arguments.
