# Conway's 99-graph: status and sources

## Before starting work

**29 December 2026. Existence remains open in the sources checked.** The target is [`Conway99Problem`](../lean/Conway99/Statement.lean), equivalently [Mathlib's `IsSRGWith 99 14 1 2`](../lean/Conway99/MathlibStatement.lean) on `Fin 99`. A disproof must include graphs whose only automorphism is the identity.

Before developing a lemma, write down its hypotheses, matrix or count, coefficient field and conclusion. Compare those with the strongest result in the relevant row below. Follow the sources to later revisions, including [Zhang's dated notes](https://github.com/mxym/math/tree/main/research/conway-99/progress) and the [Davis research catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md). Record the comparison here with a date and a source link. Explain which remaining case the lemma would exclude or what further implication it needs. A new Lean proof of an existing theorem is a formalization. Unchecked external computations cannot serve as Lean premises. Use structural arguments under [rule 4.8](../../AGENTS.md).

### Existing work and local scope

| Topic | Public work | What this repository adds or still needs |
| --- | --- | --- |
| Automorphisms | Earlier papers together leave group orders 1, 2 and 3. [Djematene's synthesis](https://github.com/amazing-source/strongly-regular-graphs-research/blob/364592cf3bcbd4359d95a850780006211b028a35/papers/conway99_asymmetric/asymmetric.tex) reports asymmetry, relying in particular on a [computer-assisted exclusion of order two](https://github.com/amazing-source/strongly-regular-graphs-research/blob/364592cf3bcbd4359d95a850780006211b028a35/papers/conway99_order2/order2.tex). | [`orderOf_ne_three`](../lean/Conway99/NoOrderThree.lean) uses Djematene's discriminant argument. [`card_aut_dvd_two`](../lean/Conway99/GroupTwo.lean) leaves orders 1 and 2. The order-two computation has not been verified here. Repeating the exclusions cannot settle the asymmetric case. |
| Triangle lattices | [Rannou's two Lean developments](https://github.com/Math680/conway99-minimal-lean/blob/d7962a9d0086f60f41d2c9cfee7d56eaf75d0408/README.md) give the rank-44 lattice of determinant 49, its dual minimum and its root bound. | [Parts 21 and 26–32](../PROOF.md) include another formalization. The lattice parameters alone give no contradiction. |
| Prisms and grids | [Wu and Peng](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/blob/main/README.md) study both counts without symmetry assumptions. [Zhang](https://github.com/mxym/math/blob/dbeb57e1a76de9fb370fa9bbc326389211f6bef1/research/conway-99/progress/2026-12-20-crossing-bound-1641/README.md) reports at most **839 prisms** and [a separate argument](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) gives at most **63 grids**. | [`prism_cap`](archive/grid_trade.md) gives 849. The proposed case at 849 is already covered by the reported stronger bound. See [what a smaller cap buys](#what-a-prism-bound-can-prove). |
| Reconstruction | [Buchanan and Codex, 28 December, reference 1](https://github.com/andrew-buchanan/Conway99/blob/d951b0000eff6ffeb146dd770370ba32f788965d/notes/rows69.html#L179) cite [this project's 26 December result](https://github.com/adambetka2/solved-conjectures/blob/a3953936d241932a4b55cde22dc21c99327ef215/conjectures/partial/conway-99-graph/docs/adjacency_rigidity.md) and give 69 rows up to a swap. | [`unique_completion` and `sharp_completion`](archive/adjacency_rigidity.md) give the sharp threshold of 74 arbitrary rows when every label must stay fixed. Uniqueness leaves existence undecided. |
| Square transport | [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/7970586b576f2d8214fa9d7af6d5824345aa6a82/results/conway-99-transport/README.md) prove ordered-edge connectivity under opposite-side moves and characterize sparse commuting matrices. [Earlier work](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/agents/2026-07-22-wave6-opposite-edge-graph.md) defines the moves. | [`cut_bound` and `single_cut`](archive/transport_energy.md) give minimum cut 36 on the **triangle** multigraph. `reversal_bound` gives at least 36 disagreements for every cyclic orientation. [`odd_return`](archive/odd_walks.md) controls walk parity on **ordered edges**. |
| Incidence and Gram ranks | [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/7970586b576f2d8214fa9d7af6d5824345aa6a82/results/conway-99-transport/binary-incidence/README.md) report binary incidence rank at least 89. [Wave 36](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/verification/wave36-ternary-polar-bound/audit.md) gives ternary triangle Gram rank at least 12 assuming no prisms. | [`incidence_rank`](archive/ternary_rank.md) gives 89 over the **ternary** field. [`rank_identity` and `gram_rank`](archive/line_rank.md) give ternary Gram rank at least **26**, with or without prisms. This excludes the rank-12 case studied in [Wave 39](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave39-cross-base-rank/README.md). |
| Ranks modulo seven | [ProofAtlas](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/) tracks the line Gram and Seidel code. [Healy-Gardner](https://zenodo.org/records/25713418) reports nine axioms for the combined Lean restriction to ranks 38, 40 and 42. | [`square_rank_add_components`](archive/prism_kernel.md) computes the rank of the **square after deletion** from a partner graph. It does not exclude any of those global ranks. |

### Diagonal signs

Use the [current dimension bounds](../PROOF.md#current-bounds) for the rational square space. The [dated comparisons](archive/source_record.md#diagonal-signs) include earlier targets that have been superseded. Check the coefficient field and the diagonal convention before reusing a result.

### What a prism bound can prove

Let $N_m$ count unordered pairs of disjoint triangles joined by exactly $m$ edges. A prism contributes one pair to $P=N_3$. In the cited crossing notes $n$ or $n_3$ often means **$N_2$**. Use $N_2+3P=4158$ before comparing bounds. Zhang's [older result](https://github.com/mxym/math/blob/main/research/conway-99-involution/uncovered-squares/README.md) gives $N_2\ge1605$ ($P\le851$). The [20 December update](https://github.com/mxym/math/blob/dbeb57e1a76de9fb370fa9bbc326389211f6bef1/research/conway-99/progress/2026-12-20-crossing-bound-1641/README.md) gives $N_2\ge1641$ ($P\le839$). Its computational dependencies have not been independently replayed here.

Each prism contributes one partner to each of two triangles. Thus $\sum_L d_L=2P$ over 231 triangles. At $P\le808$ some $d_L\le6$ and at $P\le115$ some $d_L=0$. These are averaging consequences. Neither local condition has been shown impossible. At $P=0$ the partner sets are empty and the [deletion formula](archive/prism_kernel.md) reads $0=0$. The graph would have no grids and all 2079 squares would be uncovered, consistent with the [prism moment inequalities](archive/prism_moments.md).

**Limit of the current proof.** [`Conway99.Cells.prism_range`](archive/grid_trade.md#exact-range-of-the-three-inequalities) shows that the three inequalities used in `prism_cap` allow integer counts for every $P$ from 0 through 849. The witnesses are numbers of grids and uncovered squares satisfying these inequalities. They give no evidence that a corresponding graph exists.

No positive general lower bound on $P$ was found in this review. [The C1 project](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/99_VERROU_BOULES_DE_DROITES.md) describes why its local tests leave zero possible. [Zhang's cube inequality](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/conway-99/progress/2026-12-27-cube-prism/README.md) imposes an additional restriction there. Before pursuing another upper bound $P\le b$, identify an independent reason forcing $P>b$ or a contradiction that covers the whole interval including zero.

### What the transfer results leave open

[Spanning](archive/crossing_span.md) allows the orientation to vary. [Simultaneous crossings](archive/simultaneous_crossings.md) give at least 27 separate single-triangle changes from one orientation, without guaranteeing that those triangles form a basis. [Weighted transfer](archive/weighted_basis.md) achieves independent inputs on a chosen basis when the outside weights are sufficiently small. It does not establish this at unit weights. Even there, 54 outputs in a space of dimension 44 must satisfy at least ten relations. [Independence on any three pairs](archive/forest_transfer.md) restricts their support but does not prevent longer relations.

The search found no exact match for the quantitative transport, [binary basis and forest](archive/binary_bases.md), weighted transfer or prism deletion statements. Priority remains unverified. This comparison used the linked sources, repository histories, arXiv, Zenodo, HAL, DataCite, Figshare and citing-paper searches on OpenAlex and Semantic Scholar. Preprints.org denied direct access. The comparison reflects the sources accessible on the date above.

## Source record

The [full comparison](archive/source_record.md) keeps the primary references, search dates, unrefereed claims and formal statements. This is a dated literature record. Refresh it before claiming priority or starting a new proof under the [repository rules](../../AGENTS.md).

### Commuting pairs, 30 December 2026

The [local calculation W1–W2](derivations/commuting_pairs.md) concerns every root of every graph in the locked problem. For the rational fixed space of [squareChannel](../lean/Conway99/ChannelSpace.lean), restrict to matrices vanishing on the closed neighborhood columns. The target is dimension at least $2m-1011$ and injectivity of any exterior diagonal selection by reduction modulo two. The approach counts the row and column constraints on the allowed boundary positions. The sparse commuting matrices in the Davis comparison above have different support. A dimension ceiling of 90 at one root is still needed for $m\le550$. This is a local formalization project. Some searches were incomplete, including rate limits at Zenodo and Semantic Scholar and denied access at Preprints.org.

**One-root target, 30 December 2026.** For every finite graph with Mathlib parameters $99,14,1,2$, find some root $x$ with $w_x=\dim_{\mathbb Q}\mathcal W_x\le90$ in [W1](derivations/commuting_pairs.md). This would give $m\le550$ even in the asymmetric case. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) still lists existence as open. W1 and exterior injectivity are in Lean. W2 leaves the rank hypothesis open. Analyze residues of the supported differences modulo powers of two, retaining the zero columns at every level. The [triangle lift](diagonal_lifts.md) uses other supports. The [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md) and [Zhang directory](https://github.com/mxym/math/tree/main/research/conway-99/progress) yielded no matching statement in the searches. Access gaps include Semantic Scholar, Preprints.org, LeanSearch and Hexagon. No priority claim.

### Seidel signs, 2 January 2027

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) remains open in
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) and
[Prove2Me](https://prove2.me/theorems/7bc34ad9-a7f2-480e-ac84-4cfe4cd5042a).
The [finite-field identity](https://prove2.me/theorems/52256ae4-b362-4273-8348-bc537fea493f)
uses the opposite Seidel sign and gives square zero.
[ProofAtlas](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/)
compares rank and distance restrictions. The [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md)
and [Zhang's progress files](https://github.com/mxym/math/tree/df03536644bd0987a10ad6db1171e9ac10716ef0/research/conway-99/progress)
were checked for related short-vector work. The local notes on binary kernel words and
the centered lattice precede this work. The [one-zero condition](seidel_lifts.md) concerns
the entire kernel modulo seven, even with no prescribed coordinate sum.
An exclusion would still require an extra sign vector or another contradiction.

The repository's preprint, citation, problem and formalization searches
did not locate a resolution. Coverage was limited by rate limits or access
failures at Zenodo, Preprints.org, Erdős Problems, conjectures.io and parts
of Semantic Scholar. OpenAlex indexed follow-ups to related papers.
No priority claim is made.
