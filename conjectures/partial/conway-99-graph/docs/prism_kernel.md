# Prism-deletion kernel and exact rank deficit

Claimed work area: branch `neon/prism-kernel`, extending [Prism counts and modular rank](prism_rank.md) within `Conway99.PrismRank`. The overarching target remains `¬ Conway99Problem` ([Statement](../lean/Conway99/Statement.lean)), equivalently nonexistence of a finite simple graph with Mathlib's `G.IsSRGWith 99 14 1 2` ([MathlibStatement](../lean/Conway99/MathlibStatement.lean)). Existence of an $\mathrm{srg}(99,14,1,2)$ remains open ([Conway, Problem 2](https://oeis.org/A248380/a248380.pdf); [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)). The theorems below are exact structural characterizations holding for every $\mathrm{srg}(99,14,1,2)$ with no symmetry hypothesis and no enumeration or solver search.

## Setup

Over $\mathbb{F}_7$, let $B$ be the triangle-vertex incidence matrix, $S = I + 2A - J$, and $H = B S B^T$ ([PrismRank.lean](../lean/Conway99/PrismRank.lean)). For a fixed triangle $L \in \mathrm{Lines}(G)$, let $D = \mathrm{Partners}(L) = \{M : H_{LM} = 4\}$ be its prism partners and $C = \mathrm{Rest}(L) = \{M : H_{LM} \ne 4\}$ be the retained triangles. Partition
$$
H = \begin{pmatrix} R & X \\ X^T & Z \end{pmatrix},
$$
where $R = \mathrm{residual}(L) = H_{CC}$, $X = \mathrm{cross}(L) = H_{CD}$, and $Z = \mathrm{partnerGram}(L) = H_{DD}$. From [PrismDeletion.lean](../lean/Conway99/PrismDeletion.lean), $H^2 = 0$, $\operatorname{rank} R = \operatorname{rank} S = \operatorname{rank} H$, $R^2 = -X X^T$, and $\operatorname{rank}(R^2) \le |D|$. Let $K_L = \ker X \subseteq \mathbb{F}_7^D$, and let $K_L^\perp$ denote its orthogonal complement under the standard dot product on $\mathbb{F}_7^D$.

## Linear-algebraic rank deficit and block reduction

[RankDeficit.lean](../lean/Conway99/RankDeficit.lean) establishes the following identities in `Conway99.PrismRank`:

* **General rank-deficit identity** (`rank_mul_transpose_add_deficit`, `rank_mul_transpose_deficit`): for any matrix $X \in F^{\iota \times \kappa}$ over any field $F$, $\operatorname{im}(X^T) = (\ker X)^\perp$, and hence
  $$
  |\kappa| - \operatorname{rank}(X X^T) = \dim(\ker X) + \dim(\ker X \cap (\ker X)^\perp).
  $$
* **Instantiation to $R^2$** (`square_rank_add_deficit`, `rank_deficit`): since $H^T = H$ and $R^2 = -X X^T$,
  $$
  \delta_L := |D| - \operatorname{rank}(R^2) = \dim K_L + \dim(K_L \cap K_L^\perp).
  $$
* **Block kernel extension** (`ker_cross_eq_ker_partnerCols`, `mem_partnerKernel_iff_block`): since $\operatorname{rank} R = \operatorname{rank} H$, the $C$-rows of $H$ have the same kernel as $H$, giving
  $$
  \ker X = \ker \begin{pmatrix} X \\ Z \end{pmatrix},
  $$
  so $c \in K_L \iff H_{:,D} c = 0$.
* **Reduction to vertex functions** (`mem_partnerKernel_iff_seidel`): using $H_{:,D} = B S B_D^T$ and $(B^T B) S = 3 S$ over $\mathbb{F}_7$,
  $$
  c \in K_L \iff S B_D^T c = 0.
  $$

## Incidence geometry of prism partners

[PartnerGeometry.lean](../lean/Conway99/PartnerGeometry.lean) derives the partner geometry around $L$ from `G.IsSRGWith 99 14 1 2`:

* **Pairwise disjointness and partner cap** (`partners_pairwise_disjoint`, `card_partners_le_twelve`): distinct partners $P, Q \in D$ are vertex-disjoint. Indeed, a shared vertex $y \in P \cap Q$ has a unique neighbor $x \in L$; for any other $x' \in L$, the non-adjacent pair $(y, x')$ has exactly two common neighbors, one of which is $x$, forcing $P$ and $Q$ to share the neighbor of $x'$ as well, and hence to coincide by $\lambda = 1$. Since each partner contains a distinct neighbor of $x$ outside $L$, $|D| \le 12$.
* **Unique outside mate and crossing masses** (`partner_vertex_unique_outside_neighbor`, `non_partner_neighbor_mate`, `partner_mass_eq_three_of_ge_two`, `partner_mass_ne_two`): for any $y \in P \in D$ with unique neighbor $x \in L$, let $w$ be the unique common neighbor of $x$ and $y$. Then $w \notin L \cup P$, and for every $Q \in D \setminus \{P\}$ and every $z \in Q$, $y \sim z \iff z = w$. Likewise, a vertex $v \in N(x) \setminus (L \cup U_D)$ (where $U_D = \bigcup_{P \in D} P$) can be adjacent in $U_D$ only to the common neighbor of $x$ and $v$. Furthermore, between distinct partners $P, Q \in D$, if $\operatorname{mass}(P, Q) \ge 2$ then $\operatorname{mass}(P, Q) = 3$ (so $\operatorname{mass}(P, Q) \in \{0, 1, 3\}$).
* **Partner graph and closed components** (`partnerGraph`, `saturated`, `IsClosedComp`, `closedComps`): define $\Gamma_L$ on $D$ by $P \sim Q \iff P \ne Q \land \operatorname{mass}(P, Q) > 0$. Call $P \in D$ *saturated* if every vertex of $P$ has a neighbor in $U_D \setminus P$ (equivalently, all three of its mates lie in $U_D$). Call a connected component $C$ of $\Gamma_L$ *closed* if every $P \in C$ is saturated.
* **Even sizes and $K_3 \square K_3$ grids** (`closedComp_even_card`, `closedComp_two_le_card`, `closedComp_card_two_iff_grid`, `closedComps_card_two_eq_gridCount`): fixing $x \in L$, the mate relation induces a fixed-point-free involution on every closed component $C$, so $|C|$ is even and $2 \le |C| \le 12$. A closed component $C$ satisfies $|C| = 2$ if and only if $L \cup U_C \in \operatorname{grids}(G)$ (an induced $K_3 \square K_3$ grid containing $L$); hence the number of size-2 closed components equals $g_L := |\{R \in \operatorname{grids}(G) : L \subseteq R\}|$.
* **Closed-shell sum-of-squares identity** (`partnerUnion_moment_sq`, `closedComp_int_identity`, `closedComp_exterior_hit`, `closedComp_seidel_eq`): for any subset $S \subseteq D$ with $p = |S|$ and $U = \bigcup_{P \in S} P$,
  $$
  \sum_{v \in V} \bigl(p + 3p\,\mathbf{1}_L(v) - p\,\mathrm{hit}(L,v) + 6\,\mathbf{1}_U(v) - 2\,\mathrm{hit}(U,v)\bigr)^2 = 28\bigl(9p - \mathrm{mass}(U,U)\bigr).
  $$
  When $S$ is a closed component $C$, every vertex of $U_C$ has $\mathrm{hit}(U_C, v) = 3$, so $\mathrm{mass}(U_C, U_C) = 9p$ and the summand vanishes identically over $\mathbb{Z}$. Consequently:
  1. every distant vertex $v \in N_2(L)$ satisfies $2\,\mathrm{hit}(U_C, v) = |C|$, and
  2. reducing modulo $7$ gives $S \mathbf{1}_{U_C} = 3 |C|\, S \mathbf{1}_L$ over $\mathbb{F}_7$.

## Exact kernel characterization and rank deficit

[PrismKernel.lean](../lean/Conway99/PrismKernel.lean) evaluates $S f$ on $f = B_D^T c$ (`seidel_partnerVec_root`, `seidel_partnerVec_partner_matched`, `seidel_partnerVec_partner_unmatched`, `seidel_partnerVec_outside`, `seidel_partnerVec_near_outside`):

* at $x \in L$: $(S f)(x) = -\sum_{P \in D} c_P$;
* at $y \in P \in D$ whose mate $w$ lies in $Q \in D \setminus \{P\}$: $(S f)(y) = 5 c_P + 2 c_Q - 3 \sum_{R \in D} c_R$;
* at $y \in P \in D$ whose mate $w \notin U_D$: $(S f)(y) = 5 c_P - 3 \sum_{R \in D} c_R$;
* at $v \notin U_D$: $(S f)(v) = 2 \sum_{P \in D} \mathrm{hit}(P, v)\, c_P - 3 \sum_{P \in D} c_P$.

Setting $S f = 0$ forces $\sum_{P \in D} c_P = 0$, $c_P = c_Q$ along every edge of $\Gamma_L$, and $c_P = 0$ at every unsaturated partner. Conversely, any such $c$ is constant on each closed component, vanishes off the closed components, and therefore satisfies $S f = 3\bigl(\sum_{P \in D} c_P\bigr) S \mathbf{1}_L = 0$ by `closedComp_seidel_eq`. This yields:

* **Exact kernel characterization** (`mem_partnerKernel_iff`, `mem_partnerKernel_iff_components`):
  $$
  c \in K_L \iff \sum_{P \in D} c_P = 0 \;\land\; \bigl(\forall P \sim_{\Gamma_L} Q,\; c_P = c_Q\bigr) \;\land\; \bigl(\forall P \text{ unsaturated},\; c_P = 0\bigr).
  $$
  Equivalently, $K_L$ consists of the functions constant on each closed component of $\Gamma_L$, zero outside the closed components, and weighted-zero-sum $\sum_{C \in \mathrm{closedComps}(L)} |C|\,\alpha_C = 0$ in $\mathbb{F}_7$.
* **Exact dimension and nondegeneracy on $K_L$** (`finrank_partnerKernel`, `partnerKernel_inf_dotOrth_eq_bot`, `finrank_partnerKernel_inf_dotOrth`): let $t_L = |\mathrm{closedComps}(L)|$. Since every closed component has even size in $\{2,4,6,8,10,12\}$, no $|C|$ is divisible by $7$, giving
  $$
  \dim K_L = \max(t_L - 1, 0).
  $$
  Moreover, the total size $\sum_{C \in \mathrm{closedComps}(L)} |C|$ of all closed components is also even and at most $|D| \le 12$, so whenever $t_L \ge 1$ it lies in $\{2,4,6,8,10,12\}$ and is never divisible by $7$. Testing against pairwise zero-sum vectors on the closed components shows
  $$
  K_L \cap K_L^\perp = \{0\}
  $$
  unconditionally for every triangle $L$.
* **Exact rank-deficit formula** (`rank_deficit_eq_closedComps`, `square_rank_eq`):
  $$
  \delta_L = |D| - \operatorname{rank}(R_L^2) = \max(t_L - 1, 0).
  $$

## Full partner rank and rank bounds

Write $d_L = |D|$, $s_L = |\mathrm{saturatedPartners}(L)|$, $u_L = |\mathrm{unsaturatedPartners}(L)|$ ($s_L + u_L = d_L$), and $g_L = |\{R \in \operatorname{grids}(G) : L \subseteq R\}|$. Using $2 t_L \le s_L$ and $4 t_L \le s_L + 2 g_L$ (`two_mul_closedComps_le_saturated`, `four_mul_closedComps_le`), [PrismKernel.lean](../lean/Conway99/PrismKernel.lean) proves:

* **Full partner rank criterion** (`full_partner_rank_iff`):
  $$
  \operatorname{rank}(R_L^2) = d_L \iff t_L \le 1.
  $$
  In particular, full partner rank holds whenever $d_L \le 3$ (`full_partner_rank_of_card_le_three`), whenever $s_L \le 3$ (`full_partner_rank_of_saturated_le_three`), whenever $\Gamma_L$ is preconnected (`full_partner_rank_of_connected`), and whenever $g_L = 0$ and $s_L \le 7$ (`full_partner_rank_of_no_grid_card_le_seven`).
* **Local lower bounds and deficit caps**:
  * $\delta_L \le 5$ always (`rank_deficit_le_five`), and $\delta_L \le 2$ whenever $g_L \le 1$ (`rank_deficit_le_two_of_gridCount_le_one`).
  * $d_L + u_L \le 2 \operatorname{rank}(R_L^2)$ (`square_rank_lower_unsaturated`), with $+2$ whenever $t_L > 0$ (`square_rank_lower_closed`), and $d_L + 2 \le 2 \operatorname{rank}(R_L^2)$ whenever $d_L \ge 2$ (`square_rank_lower_ge_two`).
  * $3 d_L + u_L \le 4 \operatorname{rank}(R_L^2) + 2 g_L$ (`four_mul_square_rank_lower`).
* **Global identities and bounds** (`card_lines_eq`, `grid_line_count`, `global_square_rank_identity`, `global_square_rank_lower`, `global_square_rank_grid_lower`, `global_square_rank_grid_bound`, `global_square_rank_le_1617`, `all_eq_seven_or_exists_le_six`): letting $P = |\mathrm{prismPairs}(G)|$ and $g = |\mathrm{grids}(G)|$,
  $$
  \sum_{L} \operatorname{rank}(R_L^2) + \sum_{L} \max(t_L - 1, 0) = 2P,
  $$
  $$
  2P + \sum_L u_L \le 2 \sum_L \operatorname{rank}(R_L^2), \qquad
  6P + \sum_L u_L \le 4 \sum_L \operatorname{rank}(R_L^2) + 12 g,
  $$
  and since $t_L \ge g_L$ with $\sum_L g_L = 6g$ over the $231$ triangles, combining with `PrismBounds.prism_balance` ($3P \le 2079 + 9g$) sharpens the global square-rank bound from $1705$ to
  $$
  \sum_{L} \operatorname{rank}(R_L^2) \le 2P + 231 - 6g \le 1617 = 7 \cdot 231.
  $$
  In particular, either every triangle $L$ has $\operatorname{rank}(R_L^2) = 7$ or some triangle satisfies $\operatorname{rank}(R_L^2) \le 6$.

## Scope

The characterization isolates the exact mechanism of rank loss under prism deletion. Unlike the abstract block-matrix example in [prism_rank.md](prism_rank.md), self-orthogonality in $K_L$ never occurs ($K_L \cap K_L^\perp = \{0\}$), and every nonzero kernel vector arises strictly from linear dependencies between two or more closed partner shells (for instance, two $K_3 \square K_3$ grids sharing $L$). Because multiple grids sharing a triangle are locally consistent with the SRG axioms, full partner rank is not forced unconditionally; it holds precisely when $t_L \le 1$. Existence of an $\mathrm{srg}(99,14,1,2)$ remains open.

## Verification

A fresh agent audited all 20 definitions and all 59 theorem statements across [RankDeficit.lean](../lean/Conway99/RankDeficit.lean), [PartnerGeometry.lean](../lean/Conway99/PartnerGeometry.lean), and [PrismKernel.lean](../lean/Conway99/PrismKernel.lean) without relying on proof bodies, translating each statement quantifier by quantifier against `G.IsSRGWith 99 14 1 2` and the `Conway99.PrismRank` definitions (59/59 theorems and 20/20 definitions passed).

All three modules compile with `-DwarningAsError=true` and contain no `sorry`, `admit`, custom axioms, or code comments. Running `#print axioms` on all 59 theorem roots via `scripts/audit.py` reported only `[propext, Classical.choice, Quot.sound]`. The joint NDJSON export (59 exported theorem roots, 25,200 declarations) was accepted independently by `leanchecker-paranoid`, `con-leche`, `con-ron`, and Lean's default kernel.

```sh
lake build +Conway99.RankDeficit +Conway99.PartnerGeometry +Conway99.PrismKernel
lake env lean --root=conjectures/partial/conway-99-graph/lean -DwarningAsError=true \
  conjectures/partial/conway-99-graph/lean/Conway99/RankDeficit.lean
lake env lean --root=conjectures/partial/conway-99-graph/lean -DwarningAsError=true \
  conjectures/partial/conway-99-graph/lean/Conway99/PartnerGeometry.lean
lake env lean --root=conjectures/partial/conway-99-graph/lean -DwarningAsError=true \
  conjectures/partial/conway-99-graph/lean/Conway99/PrismKernel.lean

lake env lean --stdin <<'LEAN'
import Conway99.PrismKernel
#print axioms Conway99.PrismRank.rank_mul_transpose_add_deficit
#print axioms Conway99.PrismRank.rank_mul_transpose_deficit
#print axioms Conway99.PrismRank.square_rank_add_deficit
#print axioms Conway99.PrismRank.rank_deficit
#print axioms Conway99.PrismRank.ker_cross_eq_ker_partnerCols
#print axioms Conway99.PrismRank.mem_partnerKernel_iff_block
#print axioms Conway99.PrismRank.mem_partnerKernel_iff_seidel
#print axioms Conway99.PrismRank.partners_pairwise_disjoint
#print axioms Conway99.PrismRank.card_partners_le_twelve
#print axioms Conway99.PrismRank.partner_vertex_unique_outside_neighbor
#print axioms Conway99.PrismRank.partner_mass_eq_three_of_ge_two
#print axioms Conway99.PrismRank.partner_mass_ne_two
#print axioms Conway99.PrismRank.closedComp_even_card
#print axioms Conway99.PrismRank.closedComp_int_identity
#print axioms Conway99.PrismRank.closedComp_exterior_hit
#print axioms Conway99.PrismRank.closedComp_seidel_eq
#print axioms Conway99.PrismRank.closedComp_card_two_iff_grid
#print axioms Conway99.PrismRank.closedComps_card_two_eq_gridCount
#print axioms Conway99.PrismRank.mem_partnerKernel_iff
#print axioms Conway99.PrismRank.mem_partnerKernel_iff_components
#print axioms Conway99.PrismRank.finrank_partnerKernel
#print axioms Conway99.PrismRank.partnerKernel_inf_dotOrth_eq_bot
#print axioms Conway99.PrismRank.rank_deficit_eq_closedComps
#print axioms Conway99.PrismRank.square_rank_eq
#print axioms Conway99.PrismRank.full_partner_rank_iff
#print axioms Conway99.PrismRank.full_partner_rank_of_card_le_three
#print axioms Conway99.PrismRank.full_partner_rank_of_saturated_le_three
#print axioms Conway99.PrismRank.full_partner_rank_of_connected
#print axioms Conway99.PrismRank.full_partner_rank_of_no_grid_card_le_seven
#print axioms Conway99.PrismRank.rank_deficit_le_five
#print axioms Conway99.PrismRank.rank_deficit_le_two_of_gridCount_le_one
#print axioms Conway99.PrismRank.square_rank_lower_unsaturated
#print axioms Conway99.PrismRank.square_rank_lower_closed
#print axioms Conway99.PrismRank.square_rank_lower_ge_two
#print axioms Conway99.PrismRank.four_mul_square_rank_lower
#print axioms Conway99.PrismRank.global_square_rank_identity
#print axioms Conway99.PrismRank.global_square_rank_lower
#print axioms Conway99.PrismRank.global_square_rank_grid_lower
#print axioms Conway99.PrismRank.global_square_rank_grid_bound
#print axioms Conway99.PrismRank.global_square_rank_le_1617
#print axioms Conway99.PrismRank.all_eq_seven_or_exists_le_six
LEAN

lake env leanexport Conway99.PrismKernel -- \
  Conway99.PrismRank.rank_deficit \
  Conway99.PrismRank.ker_cross_eq_ker_partnerCols \
  Conway99.PrismRank.mem_partnerKernel_iff_seidel \
  Conway99.PrismRank.partners_pairwise_disjoint \
  Conway99.PrismRank.closedComp_seidel_eq \
  Conway99.PrismRank.mem_partnerKernel_iff \
  Conway99.PrismRank.mem_partnerKernel_iff_components \
  Conway99.PrismRank.finrank_partnerKernel \
  Conway99.PrismRank.partnerKernel_inf_dotOrth_eq_bot \
  Conway99.PrismRank.rank_deficit_eq_closedComps \
  Conway99.PrismRank.full_partner_rank_iff \
  Conway99.PrismRank.global_square_rank_identity \
  Conway99.PrismRank.global_square_rank_le_1617 \
  Conway99.PrismRank.all_eq_seven_or_exists_le_six > /tmp/prism_kernel.export
lake env leanchecker-paranoid --from-export /tmp/prism_kernel.export
lake env con-leche /tmp/prism_kernel.export
lake env con-ron /tmp/prism_kernel.export
```
