# Spectral defect and lower-bound tests

## Target and status on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked Mathlib statement](../lean/Conway99/MathlibStatement.lean) unchanged. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists $(99,14,1,2)$ as open. For every finite vertex type $V$ and every simple graph $G$ on $V$ satisfying $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, with no assumption on automorphisms, grids or prisms, write

$$
m=\dim_{\mathbb Q}\mathrm{squareSpace}(G),\qquad
k=\dim_{\mathbb Q}\mathrm{edgeKernel}(G),\qquad
p=\dim_{\mathbb Q}\mathrm{periodSpace}(G).
$$

The target examined here is the lower bound $350\le m$, which [`spectral_equivalents`](../lean/Conway99/SpectralRelations.lean) shows to be equivalent to `SpectralRelations`, to $\dim_{\mathbb Q}\mathrm{modeImage}(G)\le1729$, and to $52+k\le p$.

**The unconditional lower bound $350\le m$ was not proved.** The unconditional bounds in the library remain $288\le m$ from [`edge_gap_bounds`](../lean/Conway99/EdgeGap.lean) and $m\le750$ from [`cube_upper`](../lean/Conway99/CubeLoss.lean). By `three_fifty_period_barrier` below, $350\le m$ cannot hold on any graph with $p\le51+k$; in particular, any graph with $p=0$ has $m\le298$.

Two lower-bound mechanisms and their exact obstructions are formalized in [ThinMoments](../lean/Conway99/ThinMoments.lean) and [SpectralDefect](../lean/Conway99/SpectralDefect.lean):

1. A dual rank-cap lower-bound test on `signs G` driven by the spectral defect contraction $\Delta=P(I-\Pi_{\mathrm{mixed}})P$ of trace $6645/7$ and exact rank $2079-m$, yielding explicit Rayleigh-floor, shift-floor and quadratic spectral-concentration criteria for $350\le m$.
2. Exact moments and a Frobenius conservation law on the $364$-dimensional space of thin edge weights, evaluating $\operatorname{tr}(\Theta\circ O)=-28-\tfrac{4}{99}|\mathrm{prismPairs}(G)|$, identifying `edgeKernel G` with the kernel of $11\Theta+\Theta O\Theta$ on $\operatorname{im}\Theta$, and splitting the parallel-dart fourth moment into an unconditional untwisted cube term and the Möbius $4$-ladder count `mobiusMass G`.

## Statements proved in Lean

All declarations live in `Conway99.Correspondence` and hold for every finite simple graph $G$ satisfying $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$.

### Thin moments and Möbius fourth-moment split ([ThinMoments.lean](../lean/Conway99/ThinMoments.lean))

Write $\Theta=\mathrm{thinProjection}(G)$, $O=\mathrm{opposite}(G)$, $P_d$ for the adjacency matrix of $\mathrm{parallel}(G)$ on $G.\mathrm{Dart}$, $E_d=\mathrm{flipSum}(G)$, $\mathrm{thinGap}(G)=11\Theta+\Theta\circ O\circ\Theta$, and

$$
\mathrm{mobiusMass}(G)=\sum_{a,b\in G.\mathrm{Dart}}\mathrm{twoSteps}(G)_{a,b}\,\mathrm{twoSteps}(G)_{a,b^{\mathrm{symm}}}.
$$

| Statement | Content |
| --- | --- |
| `return_mass_prisms` | $\mathrm{returnMass}(G)=24\,|\mathrm{prismPairs}(G)|$ |
| `thin_opposite_exact` | $\operatorname{tr}(\Theta\circ O)=-28-\mathrm{returnMass}(G)/594$ |
| `thin_opposite_prisms` | $\operatorname{tr}(\Theta\circ O)=-28-\tfrac{4}{99}|\mathrm{prismPairs}(G)|$ |
| `thin_opposite_window` | $-2056/33\le\operatorname{tr}(\Theta\circ O)\le-28$ |
| `thin_sandwich_energy` | For $X\in\mathrm{Thin}(G)$, $\|AXA\|_F^2=155\,\|X\|_F^2+\langle X,OX\rangle$. |
| `thin_frobenius_conservation` | For $X\in\mathrm{Thin}(G)$, $\|OX\|_F^2+\sum_{i\not\sim j}(AXA)_{ij}^2=154\,\|X\|_F^2+3\langle X,OX\rangle$. |
| `thin_gap_nonneg` | $0\le\langle X,\mathrm{thinGap}(G)\,X\rangle$ for every rational matrix $X$. |
| `thin_gap_kernel` | $\operatorname{im}\Theta\cap\ker\mathrm{thinGap}(G)=\mathrm{edgeKernel}(G)$ |
| `thin_gap_rank` | $\dim_{\mathbb Q}\operatorname{im}\mathrm{thinGap}(G)+k=364$ |
| `thin_gap_trace` | $\operatorname{tr}\mathrm{thinGap}(G)=3976-\tfrac{4}{99}|\mathrm{prismPairs}(G)|$ |
| `untwisted_steps_energy` | $\sum_{a,b}\mathrm{twoSteps}(G)_{a,b}^2\le 228\cdot1386+\mathrm{returnMass}(G)+\mathrm{bendMass}(h)/4$ |
| `fold_fourth_mobius` | $\mathrm{foldTrace}\,E_d\,P_d^4\le 515592+\mathrm{returnMass}(G)+\mathrm{bendMass}(h)/4+\mathrm{mobiusMass}(G)$ |
| `mobius_edge_gap` | $23\cdot4944^2\,k+9520\,\mathrm{returnMass}(G)\le 3901468032+7680\,\mathrm{mobiusMass}(G)$ |
| `square_lower_of_mobius_nine` | $\mathrm{mobiusMass}(G)\le161\cdot1386\implies k\le9\land 289\le m$ |
| `square_lower_of_mobius_eight` | $\mathrm{mobiusMass}(G)\le108\cdot1386\implies k\le8\land 290\le m$ |
| `square_lower_of_mobius_seven` | $\mathrm{mobiusMass}(G)\le55\cdot1386\implies k\le7\land 291\le m$ |
| `square_lower_of_mobius_six` | $\mathrm{mobiusMass}(G)\le3\cdot1386\implies k\le6\land 292\le m$ |

### Spectral defect and dual rank-cap lower bounds ([SpectralDefect.lean](../lean/Conway99/SpectralDefect.lean))

Write $P=\mathrm{signProjection}(G)$, $L(X)=AX+XA+X$, $T=PLP$, $Z(X)=P(A(PX)A)$, $D_-=\mathrm{negativeLayer}(G)$,

$$
D_+=\mathrm{positiveLayer}(G)=-\tfrac1{44}\,B\circ E\circ\ell\circ P,
$$

where $E=\mathrm{projE}(G)$, $\ell=\mathrm{loads}(V)$ and $B=\mathrm{potential}(G)$. Define

$$
\mathrm{shiftDefect}(G)=P\circ L\circ L\circ P,\qquad
\mathrm{spectralDefect}(G)=\tfrac1{49}\,\mathrm{shiftDefect}(G)-\tfrac{540}{539}\,D_--\tfrac{550}{441}\,D_+.
$$

| Statement | Content |
| --- | --- |
| `positive_dimension` | $\dim_{\mathbb Q}\operatorname{im}D_+=54$ |
| `shift_defect_kernel` | $\mathrm{signs}(G)\cap\ker\mathrm{shiftDefect}(G)=\mathrm{squareSpace}(G)$ |
| `shift_defect_rank` | $\dim_{\mathbb Q}\operatorname{im}\mathrm{shiftDefect}(G)+m=2079$ |
| `shift_defect_range` | $\operatorname{im}\mathrm{shiftDefect}(G)=\mathrm{modeImage}(G)$ |
| `shift_defect_eq` | $\mathrm{shiftDefect}(G)=2(Z+12P)+T+135D_-+44D_+$ |
| `shift_defect_trace` | $\operatorname{tr}\mathrm{shiftDefect}(G)=51975$ |
| `spectral_defect_move` | $\mathrm{spectralDefect}(G)=\tfrac{2}{49}(Z+12P)+\tfrac1{49}T+\tfrac{135}{77}D_--\tfrac{22}{63}D_+$ |
| `spectral_defect_trace` | $\operatorname{tr}\mathrm{spectralDefect}(G)=6645/7$ |
| `spectral_defect_eq_proj` | $\mathrm{spectralDefect}(G)=P\circ(I-\mathrm{crossProjection}(G))\circ P$ |
| `spectral_defect_bounds` | $0\le\langle X,\mathrm{spectralDefect}(G)\,X\rangle\le\|PX\|_F^2$ for every matrix $X$. |
| `spectral_defect_kernel` | $\mathrm{signs}(G)\cap\ker\mathrm{spectralDefect}(G)=\mathrm{squareSpace}(G)$ |
| `spectral_defect_rank` | $\dim_{\mathbb Q}\operatorname{im}\mathrm{spectralDefect}(G)+m=2079$ |
| `spectral_defect_range` | $\operatorname{im}\mathrm{spectralDefect}(G)=\mathrm{modeImage}(G)$ |
| `range_rank_cap` | If $R(X)$ is symmetric for all $X$ and $c\|X\|_F^2\le\langle X,R(SX)\rangle$ on $\operatorname{im}R$, then $c\dim_{\mathbb Q}\operatorname{im}R\le\operatorname{tr}(R\circ S)$. |
| `square_lower_test` | If in addition $c\ge0$ and $\mathrm{signs}(G)\cap\ker R\subseteq\mathrm{squareSpace}(G)$, then $2079c-\operatorname{tr}(R\circ S)\le c\,m$. |
| `three_fifty_of_operator_cap` | If $c>0$, $\mathrm{signs}(G)\cap\ker R\subseteq\mathrm{squareSpace}(G)$, $c\|X\|_F^2\le\langle X,R(SX)\rangle$ on $\operatorname{im}R$, and $\operatorname{tr}(R\circ S)<1730c$, then $350\le m$. |
| `spectral_floor_lower` | If $c\ge0$ and $c\|X\|_F^2\le\langle X,\mathrm{spectralDefect}(G)\,X\rangle$ on $\mathrm{modeImage}(G)$, then $2079c-6645/7\le c\,m$. |
| `three_fifty_of_spectral_floor` | If $c>1329/2422$ satisfies the same floor on $\mathrm{modeImage}(G)$, then $350\le m$. |
| `shift_floor_lower` | If $c\ge0$ and $c\|X\|_F^2\le\|LX\|_F^2$ on $\mathrm{modeImage}(G)$, then $2079c-51975\le c\,m$. |
| `three_fifty_of_shift_floor` | If $c>10395/346$ satisfies the same floor on $\mathrm{modeImage}(G)$, then $350\le m$. |
| `quadratic_defect_lower` | If $c\ge0$ and $c\|X\|_F^2\le(a+b)\langle X,\Delta X\rangle-\|\Delta X\|_F^2$ on $\mathrm{modeImage}(G)$ for $\Delta=\mathrm{spectralDefect}(G)$, then $2079c-((a+b)\tfrac{6645}{7}-\operatorname{tr}\Delta^2)\le c\,m$. |
| `three_fifty_of_defect_concentration` | If $c>0$ satisfies the same quadratic inequality and $(a+b)\tfrac{6645}{7}-\operatorname{tr}\Delta^2<1730c$, then $350\le m$. |
| `spectral_defect_source_compress` | $\mathrm{thinSource}(G)^*\circ\mathrm{spectralDefect}(G)\circ\mathrm{thinSource}(G)=\tfrac{2}{49}\,\mathrm{thinGap}(G)$ |
| `spectral_defect_second_upper` | $\operatorname{tr}(\mathrm{spectralDefect}(G)^2)\le\tfrac{8564762}{11319}+\tfrac{33}{4802}|\mathrm{prismPairs}(G)|\le\tfrac{120831229}{158466}$ |
| `spectral_defect_variance_lower` | $\tfrac{29598281}{158466}\le\operatorname{tr}\mathrm{spectralDefect}(G)-\operatorname{tr}(\mathrm{spectralDefect}(G)^2)$ |
| `three_fifty_of_grids` | $53+k\le|\mathrm{grids}(G)|\implies 350\le m$ |
| `three_fifty_period_barrier` | $(p\le51+k\implies m\le349)\land(p=0\implies m\le298)$ |

## Arguments

### 1. Exact spectral defect contraction and dual rank-cap lower bounds

In [`JointRank`](../lean/Conway99/JointRank.lean), `square_rank_test` obtains upper bounds on $m$ from operators $R$ satisfying $\mathrm{squareSpace}(G)\subseteq\mathrm{signs}(G)\cap\ker R$ (so $\operatorname{rank}R\le 2079-m$) together with an upper bound $\langle X,R(SX)\rangle\le c\|X\|_F^2$ on $\operatorname{im}R$. Reversing both directions gives a lower-bound method for $m$:

* When $\mathrm{signs}(G)\cap\ker R\subseteq\mathrm{squareSpace}(G)$, rank-nullity on the $2079$-dimensional space `signs G` gives $2079-m\le\operatorname{rank}R$.
* Applying `symmetric_range_bound` to $-S$ and $-c$ shows that a lower bound $c\|X\|_F^2\le\langle X,R(SX)\rangle$ across $X\in\operatorname{im}R$ forces $c\,\operatorname{rank}R\le\operatorname{tr}(R\circ S)$.
* Combining the two inequalities for $c\ge0$ gives $2079c-\operatorname{tr}(R\circ S)\le c\,m$.

To supply an operator $R$ with **exact** kernel `squareSpace G` inside `signs G` rather than a proper superset, start with $\mathrm{shiftDefect}(G)=P\circ L^2\circ P$. Self-adjointness of $P$ and $L$ gives $\langle X,P L^2 P X\rangle=\|L(PX)\|_F^2$, so a matrix $X\in\mathrm{signs}(G)$ lies in $\ker(P L^2 P)$ if and only if $LX=0$, that is $X\in\mathrm{squareSpace}(G)$. Orthogonality to `squareSpace G` and [`mode_image_rank`](../lean/Conway99/BalancedCancellation.lean) identify $\operatorname{im}(P L^2 P)$ with `modeImage G`, of dimension $2079-m$.

Expanding $L^2 Y$ for $Y=PX$ with $A^2=12I-A+2J$ gives

$$
L^2 Y=24Y+LY+2AYA+2(JY+YJ).
$$

Here $JY+YJ=\mathrm{endpoints}(\ell Y)$ and $2P(\mathrm{endpoints}(g))=-Bg$. Decomposing $\ell Y$ along $I=\Pi_1+E+F$ kills the $\Pi_1$ piece because $PJ=0$, while on $E$ the half-Laplacian $\tfrac12(14I-A)$ acts by $11/2$ and $(A-11I)(11/2)=-44$, making $D_+$ an idempotent projector of trace $54$ orthogonal to $D_-$. This yields `shift_defect_eq` and $\operatorname{tr}(P L^2 P)=2\cdot20790+2079+135\cdot44+44\cdot54=51975$.

Decomposing $Y=PX$ into the nine spectral blocks of $\{\Pi_1,E,F\}$ separates the $L^2$-eigenvalues on `{Y ∈ Sym : 1ᵀ Y 1 = 0}` into $0$ on $EYF+FYE=\mathrm{crossProjection}(G)\,Y$, $49$ on $EYE+FYF$, $324=49+275$ on $\Pi_1 YE+EY\Pi_1$, and $121=49+72$ on $\Pi_1 YF+FY\Pi_1$. Subtracting the excess $(275\cdot\tfrac{2}{9})D_++(72\cdot\tfrac{15}{22})D_-$ and dividing by $49$ isolates

$$
\mathrm{spectralDefect}(G)=P\circ(I-\mathrm{crossProjection}(G))\circ P,
$$

which is a positive contraction on `signs G` with exact kernel `squareSpace G`, exact range `modeImage G`, and exact trace $\tfrac1{49}\cdot51975-\tfrac{540}{539}\cdot44-\tfrac{550}{441}\cdot54=6645/7$. Writing $\mathrm{jointMove}(G,\tfrac{2}{49},\tfrac1{49},\tfrac{135}{77})=\Delta+\tfrac{22}{63}D_+$, nonnegativity $\operatorname{tr}(D_+\circ\Delta)\ge0$ together with `joint_second`, `joint_trace`, `contact_trace`, `layer_trace` and `square_moment` yields $\operatorname{tr}\Delta^2\le\tfrac{8564762}{11319}+\tfrac{33}{4802}|\mathrm{prismPairs}(G)|\le\tfrac{120831229}{158466}$, so $\operatorname{tr}(\Delta(I-\Delta))\ge\tfrac{29598281}{158466}$. Because $2079-349=1730$ and $(6645/7)/1730=1329/2422$, any Rayleigh floor $c > 1329/2422$ for `spectralDefect G` on `modeImage G` (or quadratic concentration bound with $(a+b)\tfrac{6645}{7}-\operatorname{tr}\Delta^2 < 1730c$) forces $350\le m$.

### 2. Exact thin opposite trace, Frobenius conservation and Möbius 4-ladders

In [`OppositeTrace`](../lean/Conway99/OppositeTrace.lean) the pointwise bound $\mathrm{starPart}(O(e_{xy}))_{xy}\le 2/33$ gave $\operatorname{tr}(\Theta\circ O)\ge-84$. Because $\Theta=Q-\mathrm{starPart}$ and $(Q(O(e_{xy})))_{xy}=0$ on every edge, $\operatorname{tr}(Q\circ O)=0$ identically and

$$
\operatorname{tr}(\Theta\circ O)=-\operatorname{tr}_V\bigl(q\cdot(\ell\circ Q\circ O\circ Q\circ\mathrm{endpoints})\bigr).
$$

Writing $N=\tfrac13(2M_d-\mathrm{tripleSum})$ on $V\times G.\mathrm{Dart}$ represents $Q(\mathrm{endpoints}(g))$ on darts as $N^{\mathsf T}g$ and $\ell\circ Q\circ O\circ Q\circ\mathrm{endpoints}$ as $\tfrac12 N P_d N^{\mathsf T}$. From `ends_gram`, `turned_gram`, `turned_cross` and $A^2=12I-A+2J$,

$$
9\,N P_d N^{\mathsf T}=32I+32A-32J+\mathrm{tripleTrace}.
$$

Since $JN=0$, the $J$ term of $q=\tfrac{5}{22}I+\tfrac1{66}A-\tfrac{29}{6534}J$ drops out; $\operatorname{tr}(32I+32A-32J+\mathrm{tripleTrace})=0$ kills the $I$ term; and $\operatorname{tr}(A(32I+32A-32J))=0$ leaves only $-\tfrac1{18}\cdot\tfrac1{66}\operatorname{tr}(A\cdot\mathrm{tripleTrace})=-\tfrac{33264+2\,\mathrm{returnMass}(G)}{1188}=-28-\mathrm{returnMass}(G)/594$. Matching `prism_mass` with [`prism_around`](../lean/Conway99/CubeLoss.lean) gives $\mathrm{returnMass}(G)=24\,|\mathrm{prismPairs}(G)|$, and [`prism_cap`](../lean/Conway99/GridTrade.lean) ($|\mathrm{prismPairs}(G)|\le849$) places $\operatorname{tr}(\Theta\circ O)$ in $[-2056/33,-28]$.

For $X\in\mathrm{Thin}(G)$, zero row sums and zero triangle sums force $LX$ to vanish on all edges and diagonal entries, so $0=\langle X,LX\rangle=2\operatorname{tr}(AX^2)+\|X\|_F^2$ and $(AXA)_{ii}=0$. Expanding $\operatorname{tr}((AXA)^2)=\operatorname{tr}((12I-A)X(12I-A)X)$ gives $\|AXA\|_F^2=155\|X\|_F^2+\langle X,OX\rangle$. On edges $(AXA)_{ij}=(OX)_{ij}-X_{ij}$, so subtracting $\|OX-X\|_F^2$ leaves the conservation law

$$
\|OX\|_F^2+\sum_{i\not\sim j}(AXA)_{ij}^2=154\|X\|_F^2+3\langle X,OX\rangle.
$$

Adding $0\le\|11X+OX\|_F^2=121\|X\|_F^2+22\langle X,OX\rangle+\|OX\|_F^2$ gives $0\le25(11\|X\|_F^2+\langle X,OX\rangle)$, proving $\langle X,(11\Theta+\Theta O\Theta)X\rangle\ge0$; compressing $\Delta$ through `thinSource` recovers $\tfrac{2}{49}(11\Theta+\Theta O\Theta)$ directly (`spectral_defect_source_compress`). When $X\in\operatorname{im}\Theta$ satisfies $\Theta(OX)=-11X$, projection shrinkage $121\|X\|_F^2=\|\Theta(OX)\|_F^2\le\|OX\|_F^2$ and the conservation law force $OX=-11X$ and $(AXA)_{ij}=0$ off edges, hence $AXA=-12X$ everywhere and $\|LX\|_F^2=0$.

On $G.\mathrm{Dart}$, [`ThirdEnergy`](../lean/Conway99/ThirdEnergy.lean) bounded $\sum_{a,b}\mathrm{twice}(a,b)^2$ using $\mathrm{twice}(a,b)\le4$. Separating $\mathrm{twice}(a,b)=\mathrm{twoSteps}_{a,b}+\mathrm{twoSteps}_{a,b^{\mathrm{symm}}}$ bounds the untwisted term $\mathrm{twoSteps}_{a,b}+\tfrac12\mathrm{tipLoad}_{a,b}$ by $2$ instead of $4$, cutting $\sum_{a,b}\mathrm{twoSteps}_{a,b}^2$ to $228\cdot1386+\mathrm{returnMass}(G)+\mathrm{bendMass}(h)/4$ and isolating $\mathrm{mobiusMass}(G)$ as the sole remaining contributor to $\mathrm{foldTrace}\,E_d\,P_d^4$ in [`EdgeGap`](../lean/Conway99/EdgeGap.lean).

## Obstructions

### 1. Period-space obstruction to unconditional $350\le m$

By [`period_rank`](../lean/Conway99/BalancedPeriods.lean) and [`spectral_equivalents`](../lean/Conway99/SpectralRelations.lean),

$$
m+k=298+p,\qquad 350\le m\iff 52+k\le p\iff \dim_{\mathbb Q}\mathrm{modeImage}(G)\le1729.
$$

Equivalently, in `three_fifty_of_spectral_floor` the average eigenvalue of $\mathrm{spectralDefect}(G)$ on `modeImage G` is $\frac{6645/7}{2079-m}=\frac{6645/7}{1781+k-p}$, which exceeds $1329/2422=(6645/7)/1730$ if and only if $52+k\le p$. No operator test of the form `square_lower_test` can certify $350\le m$ on a graph with $p\le51+k$:

* In $K_3\square K_3$ with parameters $(9,4,1,2)$, [`RookPeriods`](../lean/Conway99/RookPeriods.lean) proves $p=0$.
* Across the eight known $(243,22,1,2)$ graphs built by [sister_graphs.py](../experiments/sister_graphs.py) from [Djematene's Zenodo 25077279 formulas](https://zenodo.org/records/25077279) ([observation_budget.md](observation_budget.md)), $k=0$ and $p\le|\mathrm{grids}|$ hold in all eight, with $G_7$ having $p=94$ out of $\dim D=13365$ ($p/\dim D\approx0.00703$, compared with $52/2079\approx0.02501$ required for $350\le m$ at $99$ vertices).
* Under the unproved asymmetric target `PeriodsFromGrids` ($p\le|\mathrm{grids}(G)|$), [`joint_targets_grids`](../lean/Conway99/SpectralRelations.lean) shows that $350\le m$ forces $|\mathrm{grids}(G)|\ge52$. Any asymmetric graph with at most $51$ grids (including any prism-free or grid-free candidate, where $p\le|\mathrm{grids}(G)|$ gives $p=0$ and $m=298-k\le298$) therefore violates $350\le m$.

### 2. Local Möbius-ladder obstruction in the fourth moment

A positive summand $\mathrm{twoSteps}_{a,b}\,\mathrm{twoSteps}_{a,b^{\mathrm{symm}}}$ in `mobiusMass G` requires non-returning $2$-step parallel walks $a\to d_1\to b$ and $a\to d_2\to b^{\mathrm{symm}}$. When the eight endpoint vertices of $a,b,d_1,d_2$ are distinct, the four squares form an $8$-vertex $3$-regular Möbius $4$-ladder (Wagner graph $M_8$), which contains four squares rather than the six squares of an untwisted $3$-cube $Q_3$.

In floating-point evaluations outside Lean on the eight $(243,22,1,2)$ graphs via `sister_graphs.py`, $\mathrm{mobiusMass}/|G.\mathrm{Dart}|$ equals $0$ on $G_1$ and $G_2$, $39.67$ on $G_3$, $34.10$ on $G_4$, $48.10$ on $G_5$, $45.03$ on $G_6$, $46.84$ on $G_7$, and $43.92$ on $G_8$ (against the scaled threshold $55$ in `square_lower_of_mobius_seven`). Locally around a single dart, however, arranging ten $3$-cubes and twenty Wagner graphs along a $10$-cycle on the external neighbors satisfies degree $14$, one common neighbor on edges and at most two common neighbors on nonedges, so local two-step incidence rules alone do not force $\mathrm{mobiusMass}(G)\le161\cdot1386$.

## Prior work

The repositories and notes compared in [literature_status.md](literature_status.md), [edge_gap.md](edge_gap.md), [edge_rank.md](edge_rank.md), [balanced_dimension.md](balanced_dimension.md) and [observation_budget.md](observation_budget.md) were checked against the statements above. No match was found for the closed formula for $\operatorname{tr}(\Theta\circ O)$, the thin Frobenius conservation law, the untwisted/Möbius fourth-moment split, or the `spectralDefect` contraction identity. The external registries in rule 2.1 were not re-queried separately for these intermediate dimension lemmas, so priority is unverified.

## Verification

Run from the repository root:

```sh
lake build --wfail +Conway99.ThinMoments +Conway99.SpectralDefect
mapfile -t roots < <(
  python3 scripts/audit.py roots conjectures/partial/conway-99-graph/lean/Conway99/ThinMoments.lean
  python3 scripts/audit.py roots conjectures/partial/conway-99-graph/lean/Conway99/SpectralDefect.lean
)
axiom_log=$(mktemp)
{
  printf 'import Conway99.ThinMoments\nimport Conway99.SpectralDefect\n'
  printf '#print axioms %s\n' "${roots[@]}"
} | lake env lean -DwarningAsError=true --stdin > "$axiom_log"
python3 scripts/audit.py list "$axiom_log" "${roots[@]}"
export_path=$(mktemp)
lake env "$(lean --print-prefix)/bin/leanexport" Conway99.ThinMoments Conway99.SpectralDefect -- "${roots[@]}" > "$export_path"
python3 scripts/audit.py export "$export_path" "${roots[@]}"
lake env "$(lean --print-prefix)/bin/leanchecker-paranoid" --from-export "$export_path"
rm -f "$axiom_log" "$export_path"
```
