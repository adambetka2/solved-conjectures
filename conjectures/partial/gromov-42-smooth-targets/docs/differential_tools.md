# Differential operators and independent relations

## Questions fixed on 27 December 2026

The target remains [Gromov 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42), as fixed in [the smooth statement](../../gromov-42-curved-targets/docs/smooth_targets.md). Its first unresolved pair in this project is $12\to79$. The [existing reduction](symbol_correction.md) locates corrections in all sufficiently high degrees. Repeated differentiation can produce those degrees from one relation. A finite-order differential inverse still has to be constructed or its generic existence refuted.

The investigation asks three questions. They concern an arbitrary characteristic-zero first-order deformation, the universal adjoint symbol, and the same symbol after Taylor expansion, respectively.

1. For a finite module $M$ with an exact first-order deformation over a commutative $\mathbb Q$-algebra $A$, let $J$ be minimal over its annihilator. Can one deduce closure of $J$ under the induced bracket assuming only that $J A_J M_J$ is finitely generated? Try reducing to a finite ideal acting identically on every layer of the maximal ideal filtration. The model is the finite-length argument in [Van den Bergh, Appendix B](https://arxiv.org/pdf/1309.6677#page=6).
2. At any nonzero characteristic prime above a failed test prime in Gromov's system, can any finite list of leading relations generate all the others locally, allowing arbitrary polynomial symbol multiples? Test this with derivations in connection variables outside the list and the existing loss of infinitely many independent connection constraints.
3. For the Taylor defect module, can one detect nonvanishing after quotienting by the parameter variables and all symbol variables? This quotient removes multiplication by positive-degree symbols. Try local finite generation and Nakayama's lemma while keeping the quotient internal to the defect module.

A positive involutivity criterion and a distinction between the last two modules would identify exactly what a finite presentation argument can access. They would not on their own construct the inverse.

## What is proved

This is a **partial result**. The first question is answered for the `StarData` class of deformations in the repository. The second has a negative answer at every indicated prime. For the third, at a prime failing the test, the correction survives the internal quotient at the origin exactly when the multiplier ideal lies in that prime. This holds for every characteristic-zero field realization of the prime.

The [source and literature review](involutivity_literature.md) explains the restrictions. The precise target is [`Gromov.Curved.Conjecture42`](../../gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean). The current dimension reduction is [`conjecture42_iff_higher_nullity`](../lean/Gromov/CurvedNonlinear/Remaining/NullityTwo.lean). With $s_n=n(n+1)/2$ and $r=q-s_n>0$, the remaining family has $3(r+3)\le n$. The same file handles $11\to67$.

### A transport equation on finite jets

Fix $n>0$, $q>s_n$. Use the [universal adjoint system](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalSystem.lean). Write $R$ for the polynomial ring in map and connection jets, $A=R[\zeta]$ for the symbol ring, $V=A^{s_n}$, $L$ for the leading relations and $\mathfrak a=\mathop{\mathrm{Ann}}\nolimits_A(V/L)$. The multiplier ideal $I\subseteq R$ consists of scalars taking every value row into the prolonged equations. A test at $P$ consists of $n+1$ equations in $P$ with a triangular Jacobian modulo $P$ and nonzero diagonal in positive-order map jets. See [`Tests`](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalBudget.lean).

Take $p:R\to K$ into a characteristic-zero field with $P=\ker p$ failing that test. Taylor expansion gives a ring map to the power series ring $`B=K[[t_*,t_1,\dots,t_n]]`$ using [`expand`](../lean/Gromov/CurvedNonlinear/Remaining/TaylorSupport.lean). Put $S=B[\zeta]$ and $F=S^{s_n}$. Transfer the [adjacent pairs](../../gromov-42-curved-targets/lean/Gromov/Curved/GradedSlice.lean) into $F\times F$ and take their **$`B`$-linear** span $G$. A pair $(u,v)$ records the top layer and the correction one degree below it. Define

```math
N=\text{image of the first projection of }G,\qquad
W=\{v:(0,v)\in G\}.
```

Both are $S$-modules, $N\subseteq W$, and $N$ is the $S$-span of the transferred leading relations. The underlying [`Combination`](../lean/Gromov/CurvedNonlinear/Remaining/PairDefect.lean) has a twisted product rule. Multiplying $u$ by $a\in S$ replaces $v$ by

```math
a v+\sum_i \partial_{\zeta_i}a\,D_i u .
```

Write $`\mathfrak m_\xi=\ker(\mathrm{centre}_\xi)`$ for evaluation of the parameters at zero and the symbol variables at $\xi$. Put $`D_\xi^d=\mathfrak m_\xi^d F`$. In this section, an observation is a $K$-linear functional $f$ on $F$. It has depth $d$ if it vanishes on $D_\xi^d$. [`finite_observations`](../lean/Gromov/CurvedNonlinear/Tools/DualTransport.lean) proves $F/D_\xi^d$ finite-dimensional over $K$.

[`transport_criterion`](../lean/Gromov/CurvedNonlinear/Tools/DualTransport.lean) gives an equivalent way to exclude $I\subseteq P$. There must be a constant $c$ such that, for every $d$ and every $f$ vanishing on $N+D_0^d$, there is an observation $g$ of depth $d+c$ satisfying

$$
                      g(u)=f(v)\qquad ((u,v)\in G).
$$

The shift $c$ can depend on $p$. One can also dispense with guessing $c$. If $I\subseteq P$, [`transport_failure`](../lean/Gromov/CurvedNonlinear/Tools/DualTransport.lean) and `rank_at_zero` give a **single** finite-depth $f$ annihilating $N$ for which no finite depth of $g$ suffices. The obstruction is precisely a nonzero value of $f$ on a zero-head pair. Thus assuming that $f$ kills $W$ in a proposed construction would assume the central missing step.

### Why finite precision works

1. [`Precision.repair`](../lean/Gromov/CurvedNonlinear/Tools/Precision.lean) applies to an additive relation over a Noetherian ring with finite first module. Its projection is a submodule $H$. It requires that multiplying a head by an element of $J^{d+1}$ allows a paired tail in $J^dF$. Artin–Rees puts $J^{d+c}E\cap H$ inside $J^{d+1}H$ for one $c$ independent of $d$. Lift that expression and subtract it from the input pair. This leaves an exact zero head and preserves the tail modulo $J^dF$.
2. [`twisted_precision` and `uniform_precision`](../lean/Gromov/CurvedNonlinear/Tools/DualTransport.lean) verify this hypothesis for $G$ directly from the product rule. A single derivative loses at most one ideal power. No commutation of arbitrary differentiation with specialization is assumed.
3. [`Precision.test`](../lean/Gromov/CurvedNonlinear/Tools/Precision.lean) gives a depth beyond which $W\subseteq N'+D_\xi^d$ is equivalent to local generation of $W$ by $N'$ for **every** $N'\subseteq W$. This uses the internal inclusion $D_\xi^d\cap W\subseteq\mathfrak m_\xi W$ and Nakayama's lemma. [`Precision.dual_lift`](../lean/Gromov/CurvedNonlinear/Tools/Precision.lean) factors a functional through a linear relation exactly when it vanishes on the tails above the prescribed head subspace.

For a finite table $T$ of universal pairs, let $G_T$ be their transferred $B$-span. Write $N_T$ for the $S$-span of its heads and $W_T$ for the $S$-span of the tails of pairs in $G_T$ with zero head. The [finite test](../lean/Gromov/CurvedNonlinear/Tools/FiniteTable.lean) finds a failure if

$$
          (u,v)\in G_T,\qquad u\in D_\xi^{2d},\qquad v\notin N_T+D_\xi^d.
$$

For every table and depth, `finite_dual` says that absence of failure is equivalent to simultaneous solvability of the linear transport equation for each observation killing $N_T+D_\xi^d$, with output depth $2d$ and the equation required only on $G_T$. Observations can be solved for separately. The equations include the parameter multiples of the listed pairs.

[`detects` and `accurate`](../lean/Gromov/CurvedNonlinear/Tools/FiniteTable.lean) give the quantifiers

$$
\forall p,\xi\quad\exists T_0,D\quad
\forall T\supseteq T_0\quad\forall d\ge D.
$$

In this range $N_T=N$, $W_T=W$, and the test fails exactly when the rank below is positive. Both filtrations include the parameter and shifted symbol variables. The uniformity over table enlargements follows from applying the twisted product estimate to *all* pairs. The factor two uses $2d\ge d+c$ eventually. The theorem supplies neither a numerical $D$ nor an algorithm certifying that $T_0$ has been reached.

At zero, [`cofinal_criterion`](../lean/Gromov/CurvedNonlinear/Tools/FiniteTable.lean) gives a target for a construction. For each prescribed finite seed and lower bound on depth, find **one** larger table and one depth above that bound where all the finite dual equations lift. This is equivalent to $I\nsubseteq P$. Success on one small table, or at only one fixed depth, does not certify it.

### The number of independent corrections

[`correctionRank`](../lean/Gromov/CurvedNonlinear/Tools/IndependentCorrection.lean) is

$$
\rho_p(\xi)=\dim_K W/(N+\mathfrak m_\xi W).
$$

The factor $\mathfrak m_\xi W$ removes prolongations of corrections. Using $\mathfrak m_\xi F$ here could discard genuine generators. [`Fiber.minimum`](../lean/Gromov/CurvedNonlinear/Tools/RelationFiber.lean) identifies the dimension with the least number of additional elements of $W$ needed to generate $W$ locally modulo $N$. It works with a split scalar evaluation and finitely generated $W$. For arbitrary $N$ the denominator is intersected with $W$. [`table_minimum`](../lean/Gromov/CurvedNonlinear/Tools/FiniteTable.lean) gives the same minimum for extra rows chosen in $W_T$ in the stable range.

Under the dimension and failed-test conditions, [`rank_criterion` and `rank_at_zero`](../lean/Gromov/CurvedNonlinear/Tools/IndependentCorrection.lean) give

$$
\rho_p(\xi)>0\quad\Longleftrightarrow\quad
\mathfrak a\subseteq\ker(\mathrm{ev}_{p,\xi}),
\qquad
\rho_p(0)>0\quad\Longleftrightarrow\quad I\subseteq P .
$$

[`Specialization.local_span`](../lean/Gromov/CurvedNonlinear/Tools/Specialization.lean) clears denominators after field extension. It uses a common overfield and a scalar-linear functional normalized at a surviving multiplier. [`support_iff`](../lean/Gromov/CurvedNonlinear/Tools/DefectLine.lean) then compares the two annihilators at a point in any extension field. A scalar killing the correction module vanishes along the full characteristic line by polynomial interpolation. Local finite generation at its origin and descent from a common overfield give `independent_at_zero` for every realization $p$, including ones whose own field has no known nonzero characteristic covector.

### A rank bound suffices

For $p,\xi,T,d$ form the $K$-linear image $R_T(d)$ of $G_T$ in

$$
(F/D_\xi^{2d})\ \times\ (F/(N_T+D_\xi^d)).
$$

Let $\pi$ project onto the first factor and put

$$
\Delta_{p,\xi}(T,d)=\dim_K R_T(d)-\dim_K\pi R_T(d).
$$

[`finite_rows`, `excess_eq` and `excess_zero`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) prove that these spaces are finite-dimensional, that $\Delta$ is the kernel dimension and that $\Delta=0$ is equivalent to the full finite dual lift, for **every** $T,d$. The difference counts all visible truncated tails. It differs from $\rho_p(\xi)$, which counts local generators after removing multiples. The construction uses algebraic quotient spaces. No executable matrix enumeration or numerical stopping test is part of this theorem.

At the origin, for a failed-test prime $P=\ker p$ in the stated dimensions there are two cases.

- If $I\nsubseteq P$, [`detects`](../lean/Gromov/CurvedNonlinear/Tools/FiniteTable.lean) and [`excess_pos`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) give a fixed seed and threshold beyond which every rank difference is zero.
- If $I\subseteq P$, [`excess_growth`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) gives

$$
\exists c\ \forall d\ \exists t_d\ \forall T\supseteq t_d\quad
\forall e\ge d,\qquad d\le \Delta_{p,0}(T,e)+c.
$$

Here the seed **can depend on** $`d`$. In particular at $e=d$ the lower bound is $d-c$. The estimate does not require unbounded growth on one fixed finite table.

**Proof of growth.** If the localized correction module were killed by any power of $\mathfrak m_0$, clearing denominators would give a scalar $a$ nonzero at the origin such that $a\zeta_i^j$ kills the correction module. Choose a characteristic line over an extension field with $i$-th coordinate nonzero. Its restriction forces $a$ to vanish at the origin by [`over_line`](../lean/Gromov/CurvedNonlinear/Tools/DefectLine.lean), contradicting that choice. This proves [`line_powers`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean).

Nakayama then makes every successive inclusion of $N+\mathfrak m_0^j W$ strict. [`Growth.lower`](../lean/Gromov/CurvedNonlinear/Tools/JetGrowth.lean) uses Artin–Rees to keep at least $d-c$ strict drops after mapping into $F/(N+D_0^d)$. That finite-dimensional image is attained by finitely many exact zero-head rows. Taking a table containing those rows and projecting from any greater depth gives the bound.

Either of two upper estimates would exclude the bad containment.

- [`bounded_criterion`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) requires one $b$ such that for every prescribed seed and lower depth one can enlarge the seed and choose a depth above the lower bound with $\Delta\le b$.
- [`savings_criterion`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) allows growth. For every $b$ find a depth $d$ such that **every** seed has some enlargement $T$ at that same depth with $\Delta_{p,0}(T,d)+b< d$. The depth must be chosen before the seed.

Both statements are proved equivalent to $I\nsubseteq P$. They give targets for an independent dimension estimate. Using that noncontainment to derive the estimate would provide no new proof.

### Why finite tables do not generate the universal system

[`fresh_multiplier`](../lean/Gromov/CurvedNonlinear/Tools/ConnectionVariation.lean) works at any failed-test prime $P$. For every finite address set $E$ there is $c\in I$ and a finite word of partial derivatives in connection variables outside $E$ taking $c$ outside $P$. If $I\subseteq P$, the word must be nonempty. The argument uses a minimal prime over the ideal stable under those derivatives and the previous loss of connection constraints.

Take a prime $J\supseteq\mathfrak a$ over $P$ missing at least one symbol variable. For every finitely generated $U\subseteq L$, [`no_finite_list`](../lean/Gromov/CurvedNonlinear/Tools/SymbolVariation.lean) gives one multiplier $c$ for all such $J$. At each $J$ a coordinate vector $e_s$ has $ce_s\in L$ outside the saturation of $U$ at $J$. The slot can vary with $J$. The reason is that differentiation preserves the span of rows independent of the selected variables, even after localization. [`outside_span`](../lean/Gromov/CurvedNonlinear/Tools/DifferentialSpan.lean) formalizes this step.

[`joint_gap`](../lean/Gromov/CurvedNonlinear/Tools/PresentationGap.lean) assumes $I\subseteq P$ as well, so such directions exist. For **any finite family** of Taylor specializations there is a finite $U$ giving the entire specialized span at each. Every finitely generated enlargement $U\subseteq V'\subseteq L$ still misses a relation locally at each direction, even though its image belongs to the span of the images of $V'$ at every selected specialization. This prevents recovering a universal finite presentation by combining a finite collection of successful Taylor calculations.

### Local involutivity

For a commutative ring, an ideal $J$ and a module $H$, [`FiniteAction.finite_powers`](../lean/Gromov/CurvedNonlinear/Tools/FiniteAction.lean) shows that if $JH$ is finitely generated then some finitely generated ideal $J'\subseteq J$ has $(J')^kH=J^kH$ for all $k$. This makes the radical condition in `nilpotence` sufficient for a common killing power.

[`finite_action_gabber`](../lean/Gromov/CurvedNonlinear/Remaining/NoetherianGabber.lean) takes a commutative $\mathbb Q$-algebra $A$, a finite $A$-module $M$, an exact `FirstOrderDeform`, and a minimal prime $J$ over $\mathop{\mathrm{Ann}}M$. The first-order algebra term must be a finite sum $\sum_i D_i(a)E_i(b)$ for derivations $D_i,E_i$. If $J A_J M_J$ is finitely generated, the antisymmetrized bracket satisfies $`\{J,J\}\subseteq J`$. `finite_action_radical` gives the radical version if the local condition holds at every minimal prime. The existing Noetherian theorems remain available. Arbitrary first-order algebra deformations and automatic finite action over the universal jet ring are outside this result.

For the actual symbol module, [`component_alternative`](../lean/Gromov/CurvedNonlinear/Tools/ComponentLoss.lean) applies to each minimal component below a surviving direction. Either the local condition fails, or its contraction lies strictly below $P$, has unbounded map-jet tests and satisfies both [`Loss`](../../gromov-42-curved-targets/lean/Gromov/Curved/Degeneration/Loss.lean) and [`InfiniteLoss`](../../gromov-42-curved-targets/lean/Gromov/Curved/Degeneration/Consequence.lean). The alternatives need not be exclusive.

## Consequence for 12 → 79

[`blocked_twelve`](../lean/Gromov/CurvedNonlinear/Tools/PresentationGap.lean) assumes failure of `Case42 12 79`. One of the following must then hold.

- At the zero-connection prime $P_0$, every field realization has a seed table and depth beyond which every enlargement and depth fails the finite dual lift. There is also a stationary witness of nullity two. Its kernel is not identified with $P_0$.
- The flat correction map is zero. There is a moving prime $P$ with the same eventual failure at every realization and the [previously derived jumps](symbol_correction.md) $1\to2$, $1\to3$ or $2\to3$ for every minimal prime under it over $I$.

`blocked_general` gives a failed-test prime with a horizontal tangent and the stated eventual failure in every admissible dimension where `Case42` fails. `blocked_iff` proves equivalence to $I\subseteq P$ at a failed-test prime. In particular, `MovingLoss` already includes this containment. Treating blocking as an independent contradiction would be circular. An algebraic obstruction also does not by itself disprove the geometric statement.

[`twelve_reduction`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) suffices with the second upper estimate for one realization of $P_0$ and one realization of each prime with failed tests, a horizontal tangent, failure of horizontal stability and the indicated jump condition. Its hypotheses do not require `MovingLoss` or $I\subseteq P$. [`rank_reduction`](../lean/Gromov/CurvedNonlinear/Tools/TableRank.lean) gives the general conditional implication from the second estimate at every failed-test prime with a horizontal tangent in the remaining dimension range. Neither upper estimate is established in that generality.

**Next construction.** Start at $P_0$ with one field realization. For a finite seed, use the adjoint equations and their commutators to extend an arbitrary observation $f$ that kills the heads, solving $g(u)=f(v)$ after adjoining further pairs. The larger table must be chosen before $f$. Try ordering the unknown coefficients of $g$ by symbol degree and use the differentiated equations to cancel the terms that couple successive degrees. A weaker target is to bound the dimension of the unresolved tails independently of depth on a cofinal family of tables. The open step is to control the differences between corrections for rows with the same head. A justification must use the geometry of the adjoint equations, since the abstract relation can admit a zero-head tail that $f$ detects. After the flat case the same issue must be controlled along a moving tangent. No step of this proposed construction is used as a Lean hypothesis.

## Yang–Mills example

The family is a specialization of the [Coleman waves as written by Bright and Singleton, equations 1–3](https://arxiv.org/pdf/1501.03858#page=3). Use the cross product convention for $\mathfrak{su}(2)$, coordinates $(x,y,z,t)$, signature $(+,+,+,-)$ and

```math
 A_m=(y e_0+x(t+z)^m e_1)\,d(t+z),\qquad m\in\mathbb N .
```

[`WaveRecovery.sharp`](../lean/Gromov/CurvedNonlinear/Tools/WaveRecovery.lean) proves smoothness, the source-free equation and the initial Gauss constraint for $E_i=F_{it}$. For the induced spatial connection $a_m$ at $t=0$, a function of $j^k_0(D_{a_m}\phi)$ recovers $\phi(0)$ for every smooth gauge parameter $\phi$ exactly when $k\ge m+1$. The lower bound even allows nonlinear recovery. The constant parameters $e_0$ and zero have identical input jets for $k\le m$.

[`WaveRecovery.sharpInverse`](../lean/Gromov/CurvedNonlinear/Tools/WaveInverse.lean) gives exactly the same threshold for a smooth field of linear recovery maps working everywhere on $\mathbb R^3$. Curvature recovers two components and the weighted quantity $z^m\phi_0$. To remove a power of $z$, differentiate the weighted component and subtract the term involving the derivative of $\phi_0$. This recovers $(j+1)z^j\phi_0$ from $z^{j+1}\phi_0$ and the measured derivative. The construction stays smooth on $z=0$.

Thus even at fixed dimension and gauge algebra, exact differential recovery in this family has no common finite order. This example tests a spatial left inverse on fixed backgrounds. It imposes no finite-energy condition, gives no mass-gap result and supplies no counterexample to generic right inversion in Gromov 42.

## Verification

The Lean entry point is [`Gromov.CurvedNonlinear`](../lean/Gromov/CurvedNonlinear.lean). Build it from the repository root with `lake build +Gromov.CurvedNonlinear`. The successful build was followed by `#print axioms` on 167 declarations including the new tools and the involutivity interface. The union was `propext`, `Classical.choice` and `Quot.sound`. A separate reader checked the statements and definitions without reading their proofs. No external research claim is imported as an axiom.
