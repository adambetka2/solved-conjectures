# Adjoint flow

The target stays [Gromov 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) as locked in [Conjecture42](../../gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean). For every positive source dimension and every smooth nondegenerate target metric in dimension $q>n(n+1)/2$, seek a finite-order differential right inverse of the linearization, depending smoothly on map jets on a strong Whitney open dense set. This would give the unrestricted dimensional range in the local lifting argument. The [source audit](../../gromov-42-curved-targets/docs/smooth_targets.md) and [prior work search](involutivity_literature.md) leave the general smooth-target question unresolved.

**Partial result.** The rank loss in [the symbol projection argument](symbol_projection.md) can be computed from the additional span of horizontal derivatives of normal determinants for a suitable family of genuine adjoint equations. It is zero or grows by at least one per degree. The second branch remains open. The bound on a single Taylor axis controls a different space.

All theorem names below are in `Gromov.CurvedNonlinear.Characteristic.Flow` unless qualified. Let $s=n(n+1)/2$, $n>0$, $q>s$. Let $R$ be the polynomial ring in map and connection jets, $A=R[\zeta]$ the symbol ring, $L\subset A^s$ the [leading adjoint relations](../../gromov-42-curved-targets/lean/Gromov/Curved/GradedSlice.lean) and $\mathfrak a=\mathop{\mathrm{Ann}}(A^s/L)$. The [multiplier ideal](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalSystem.lean) $I\subset R$ consists of scalars clearing all value rows in the prolonged adjoint equations. Fix $p:R\to K$ into a characteristic-zero field. Assume $P=\ker p$ fails [Tests](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalBudget.lean), so it has no triangular list of $n+1$ equations with nonzero diagonal partial derivatives modulo $P$ in positive-order map jets.

## A finite set of derivatives

Write $D_i$ for horizontal total differentiation, with $\zeta$ held fixed. The [symbol matrix](../../gromov-42-curved-targets/lean/Gromov/Curved/ConormalProbe.lean) uses the normal Hessian rows of $H=\partial^2 X+\Gamma(X)(\partial X,\partial X)$ and the contractions of $U=\partial X$ with $\zeta$. A probe $a$ chooses row weights $c,d$ with $cU=0$, a determinant $M_a$ of this square matrix and an order $k_a\ge0$. Both arrays are fixed by every rational derivation fixing $U$. Every $M_a$ is in $\mathfrak a$.

[escape](../lean/Gromov/CurvedNonlinear/Tools/AdjointFlow.lean) applies at a nonzero covector $\xi$. For a symbol $F$ satisfying `Coisotropic.low`, if $\partial_\zeta F(p,\xi)\ne0$, then for some $a$ and some $k\ge0$,
```math
  (H_F^k M_a)(p,\xi)\ne0,\qquad H_F G=\{F,G\}.
```
To follow one Hamiltonian or a family, take the largest ideal in the evaluation kernel stable under those Hamiltonians. [realize](../lean/Gromov/CurvedNonlinear/Tools/AdjointFlow.lean) realizes this ideal as a field kernel. The proof transfers to the Taylor ring and uses stability of a minimal prime below the evaluation point. The new coefficient kernel still fails the tests. If the ideal contains all the determinants, the normal Hessian variations in [stationary_along](../../gromov-42-curved-targets/lean/Gromov/Curved/Coisotropic/Rank.lean) force zero speed. This step requires no choice of a smooth kernel across a rank jump.

In particular $H_{\zeta_i}=D_i$. [uniform_axes](../lean/Gromov/CurvedNonlinear/Tools/AxisPowers.lean) gives one finite probe set $S$ and exponent $e$ depending only on $n,q$. For every $i,j,P$ as above there is $c\notin P$ with
```math
 c\zeta_j^e\in B_i+P[\zeta],\qquad B_i=(D_i^{k_a}M_a:a\in S).
```
A separating prime would contradict escape. An ultrafilter argument makes the choice uniform. [uniform_degree](../lean/Gromov/CurvedNonlinear/Tools/AxisDegree.lean) projects to degree $D>b$ for a uniform $b$. For each $i,P,D$ there is a common $c\notin P$ such that each $c\zeta^m$ of degree $D$ is the degree-$`D`$ component of some element of $B_i$. The adjugate argument lifts this component before specialization. Other components are unrestricted.

## The multivariate rank formula

Fix a finite set $T$ of monomial exponents. For an $A$-submodule $M\subseteq A^s$ take the $K$-span
```math
 W(M)=\mathop{\mathrm{span}}\nolimits_K\{\zeta^t p([u]_D):t\in T,\ u\in M\},
```
where $p$ acts coefficientwise. Put $U_D=W(L)$ and let $V_i=W(B_i^+A^s)$ where $B_i^+$ uses only probes with $k_a>0$. Write $\mathcal B$ for the set of pairs $(s',t+m)$ of a symmetric slot and a monomial exponent with $t\in T$, $|m|=D$. Each pair is counted once.

[fill and cost_formula](../lean/Gromov/CurvedNonlinear/Tools/HorizontalCost.lean) give
```math
 U_D+V_i=K^{\mathcal B},\qquad
 C_i(D,T)=\dim V_i-\dim(V_i\cap U_D)=|\mathcal B|-\dim U_D.
```
Indeed, the order-zero terms of $B_i$ multiply every coordinate vector into $L$. Splitting off those terms in the degree projection supplies every basis vector after specialization. The definition of $C_i$ counts only directions contributed by the positive derivatives. In particular its value is independent of the axis once the degree estimate applies.

[common_degree](../lean/Gromov/CurvedNonlinear/Tools/GeometricBound.lean) constructs, for every sufficiently large $D$ depending on $p$, one finite family $E$ of actual adjacent pairs, homogeneous in leading degree $D$. It spans the specialized degree-$`D`$ leading equations. Its Taylor rows generate locally along every nonzero line over every extension. To see the simultaneous coverage, raise each generator of degree $w$ to degree $D$ by including its multiples by $\zeta_j^{D-w}$ for all $j$. At least one of these factors is invertible along each line. The family is chosen before $i,T$.

[geometric_bound](../lean/Gromov/CurvedNonlinear/Tools/GeometricBound.lean) bounds the generic minus specialized shifted rank $\Delta_p(E,T)$ by $C_i(D,T)$. [sharp_loss](../lean/Gromov/CurvedNonlinear/Tools/SharpLoss.lean) makes the family complete over the fraction field of $R$ as well. A [nonzero multiplier](../lean/Gromov/CurvedNonlinear/Tools/ConnectionVariation.lean) fills the generic coefficient space. For this choice,
```math
                 \Delta_p(E,T)=C_i(D,T)
```
for every $i,T$. The choice need not be irredundant.

[horizontal_dichotomy](../lean/Gromov/CurvedNonlinear/Tools/HorizontalGap.lean) uses the uniform threshold $D>b$ for $C_i$ itself. If $T$ contains every monomial of degree at most $k$, then

- $I\nsubseteq P$ implies $C_i(D,T)=0$. A surviving multiplier fills the specialized space.
- $I\subseteq P$ implies $C_i(D,T)\ge k+1$. There is an extension and a nonzero $\eta$ annihilating $\mathfrak a$ at that realization. A [missing coordinate vector](../lean/Gromov/CurvedNonlinear/Tools/MissingSlot.lean) in the evaluated leading span supplies a slot $s'$. Choose $\eta_r\ne0$. All $\zeta_r^{D+j} e_{s'}$ for $0\le j\le k$ are outside $U_D$. Projection to each output degree preserves $U_D$, so their [classes are independent](../lean/Gromov/CurvedNonlinear/Tools/CoefficientGap.lean).

## What survives on an axis

For $K\hookrightarrow K'$ and $\eta\ne0$ over $K'$, substitute
```math
 f\longmapsto\sum_{\ell\ge0} (D_i^\ell f)(p,\eta)\,t^\ell/\ell!
```
into the leading matrix of any homogeneous cover of that line. [frame_inverse](../lean/Gromov/CurvedNonlinear/Tools/FrameAxis.lean) gives $BA=t^N I_s$ for the resulting matrix $A$, with $N$ depending only on $n,q$. One uses a nonzero rescaling of $\eta$ to make a local denominator a unit, then rescales back by homogeneity.

For an $m$-row cover let $Q_d$ be the row relations modulo $t^d$, $S_d$ the truncations of exact series relations and $H_d$ the truncations of the series span of restricted universal polynomial relations. Then $H_d\subseteq S_d\subseteq Q_d$, and
```math
 \dim Q_d-\dim S_d\le sN,\qquad
 \dim Q_d-\dim H_d\le msN.
```
[uniform_lift](../lean/Gromov/CurvedNonlinear/Tools/AxisRelations.lean) proves the first bound even for perturbations of $A$ starting at order $N+1$. For [uniform_restriction](../lean/Gromov/CurvedNonlinear/Tools/MinorRestriction.lean), expand $\det(BA)$ to select a maximal minor $f$ of the universal matrix $E$ with order at most $sN$ after substitution. A universal adjugate gives $CE=f I_s$. The rows of $f I_m-EC$ are universal relations. Thus multiplication by $t^{sN}$ sends $Q_d$ into $H_d$ after truncation. The [kernel of that shift](../lean/Gromov/CurvedNonlinear/Tools/AxisRestriction.lean) has dimension at most $msN$.

At a characteristic point, [positive_loss](../lean/Gromov/CurvedNonlinear/Tools/AxisGap.lean) shows $\dim Q_d-\dim H_d>0$ for every $d>0$ and every irredundant cover. An exact series relation has a nonzero constant coefficient after removing common powers of $t$. Irredundancy forces inherited relations to have zero constant coefficients. [failure_profile](../lean/Gromov/CurvedNonlinear/Tools/AxisGap.lean) combines this bounded positive loss with the earlier multivariate growth condition for an irredundant family under hypothetical failure of `Case42`. Evaluating at fixed $\eta$ turns symbol powers into scalars, so a bound on $d$-truncations cannot simply be summed over symbol degrees.

## The first derivative outside a radical

Let $L_p$ be the $K[\zeta]$-span of the coefficientwise images of $L$. For a slot $u$, set
```math
 J_u=\{G\in A:\exists m>0,\ p(G)^m e_u\in L_p\}.
```
[slot_power](../lean/Gromov/CurvedNonlinear/Tools/DerivativePowers.lean) identifies this as the pullback of a radical of a colon ideal. The positive power can depend on $G$ and $u$. Membership concerns a polynomial relation in all symbol variables.

Take any finite detecting set $S$ as in [detect_axis](../lean/Gromov/CurvedNonlinear/Tools/AxisInverse.lean). [exits_iff](../lean/Gromov/CurvedNonlinear/Tools/DerivativeExit.lean) gives
```math
 I\subseteq P\iff
 \exists u\ \forall i\ \exists a\in S\ \exists k< k_a,\qquad
 D_i^m M_a\in J_u\ (0\le m\le k),\quad D_i^{k+1}M_a\notin J_u.
```
In the forward direction choose a missing slot over one nonzero characteristic covector. Every member of $J_u$ vanishes there. On each axis some detected derivative does not vanish. Take the first departure from $J_u$ along that probe. In the reverse direction a surviving multiplier makes every $J_u$ the unit ideal.

[tangent_probe](../lean/Gromov/CurvedNonlinear/Tools/TangentPowers.lean) proves a first step of propagation. If $d$ is a derivation over $\mathbb Q$ of $R$ preserving $P$, then $dM_a\in J_u$ for every probe and slot, where $d$ differentiates coefficients. The same holds for any low symbol in $\mathfrak a$. Test membership at primes over the specialized colon ideal, pass to their fraction fields, and extend the induced derivation on the coefficient image. With $\psi$ evaluation at a covector $\eta$ and $\delta$ the extended derivation, the chain rule gives
```math
  0=\delta(\psi F)=\psi(dF)+\sum_l\psi(\partial_{\zeta_l}F)\delta(\eta_l).
```
At $\eta=0$ the last factors vanish. At nonzero $\eta$, [test_zero](../lean/Gromov/CurvedNonlinear/Tools/VerticalOrbit.lean) gives vanishing of the first factors for low symbols in $\mathfrak a$.

[tangent_failure](../lean/Gromov/CurvedNonlinear/Tools/TangentExit.lean) applies under hypothetical failure of `Case42`. One tangential prime and one detecting family work for every realization. For each realization there is one slot $u$ that works for every $d=\sum_i v_iD_i$ preserving $P$ and every $r$ with $p(v_r)\ne0$. Some probe has a last term $F=D_r^k M_a$ before the first departure. At an extension-field point killing $J_u$ we have $\psi(D_r F)\ne0$. The chain rule forces at least one of the following.

- Another $i\ne r$ has both $p(v_i)\ne0$ and $\psi(D_i F)\ne0$. This alternative allows $\eta=0$.
- $k>0$, $\eta\ne0$ and $\psi(\partial_{\zeta_l}F)\ne0$ for some $l$.

If $D_r$ itself preserves $P$, [stable_exit](../lean/Gromov/CurvedNonlinear/Tools/CovectorOrder.lean) places any first departure at an order $2\le h\le k_a$. At some nonzero covector killing $J_u$, the determinant and its first covector derivatives vanish, yet a covector derivative of order between $2$ and $h$ survives. The proof uses the chain rule repeatedly. Differentiating the coefficients once preserves vanishing through one fewer covector order.

## Remaining step

The open range is $r=q-s>0$, $3(r+3)\le n$. For each failed-test prime with a horizontal tangent in this range, a proof of $C_i(D,T)\le k$ for even one qualifying choice above would exclude $I\subseteq P$. On the complete families, assuming this estimate already excludes the entire second branch. The rank formula alone supplies no such saving.

The first derivative argument uses the original determinant's low jet order and membership in $\mathfrak a$. Membership of $D_i^k M_a$ in $J_u$ supplies neither of those facts. The next step is to use the lower adjoint equations to control the transverse derivatives when the tangent mixes axes, and the higher covector derivatives when a single axis is tangent. [exact_of_minor](../lean/Gromov/CurvedNonlinear/Tools/AxisDefect.lean) already handles a nonzero first covector derivative. Neither of the alternatives above has been excluded.

## Verification

`lake build +Gromov.CurvedNonlinear` passed. Of 227 declarations checked with `#print axioms`, one used no axioms and the others used only `propext`, `Classical.choice` and `Quot.sound`. Independent readers compared the proof-elided statements and definitions with Gromov's formulation. The strong Whitney convention on noncompact sources is the project's interpretation.
