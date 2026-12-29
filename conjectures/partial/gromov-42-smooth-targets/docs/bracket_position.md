# Taylor positions of involutive primes

## Statement

Let $A$ be a commutative rational algebra, $D_i$ a finite family of commuting derivations, and $l,r$ maps from a finite index set to the indices of $D$. Write

$$
 [f,g]=\sum_j (D_{l(j)} f D_{r(j)} g-D_{l(j)}g D_{r(j)}f).
$$

Fix a prime $G$ of $A$ and a maximal member $Q$ of the set of primes $Q'\subseteq G$ with $[Q',Q']\subseteq Q'$. Let $p$ map $A$ into the fraction field $F$ of $A/G$. The full Taylor homomorphism $T$ at $p$ in the directions $D_i$ satisfies

$$T^{-1}(T(Q) F[[x]])=Q.$$

Consequently some ring homomorphism from the series ring to a field composed with $T$ has kernel exactly $Q$. See [BracketPosition](../lean/Gromov/CurvedNonlinear/Tools/BracketPosition.lean), `bracket_position` and `bracket_point`. No finite generation hypothesis on $A$ occurs.

## Controlling the bracket

Choose $b_i\in Q$ and $h\notin Q$ with $h D_i f-\sum_j D_i b_j D_j f\in Q$ for all $f\in Q$. This follows by clearing a projection onto the span of gradients at the fraction point of $Q$.

A prime $P$ between $Q$ and $G$ is accessible if the following holds for every finite subset $S$ of $P$ and positive precision $m$. There is a bounded point $a$ of $A/Q$ in a complete ultrametric field, with $a(h)\ne0$, all elements outside $P$ mapped to units of norm one, and some $0<|c|<1$ for which $|a(S)|\le |c|^m$.

Suppose Taylor contraction at the fraction point of such a $P$ contained $f\notin Q$. Truncating the series relation through degrees below $m$ and clearing a common denominator outside $P$ gives a relation with finitely many low degree coefficient errors in $P$. Use these errors for $S$. The Taylor homomorphism $u$ at $a$ scaled by $c$ takes values in the restricted series ring over the valuation ring. It intertwines $cD_i$ with ordinary partial derivatives. In this ring take the differential core of the kernel of evaluation at zero for the fields

$$u(h)\partial_i-\sum_j u(D_i b_j)\partial_j.$$

The core is prime, contains $u(Q)$ and avoids $u(h)$. Map the quotient into an algebraically closed field by $\psi$.

The lemma `disc_smoothing` supplies a valuation $v$ for which the series ring maps to integral elements, small constants stay small, and every integral tangent vector to the kernel of $\psi$ differentiates series with value bounded by their own value. The construction uses Noether normalization of the reduction. Finite relations expressing one and the products of variables with module generators lift by repeated division by a small constant and completeness. This gives finiteness over restricted series in the lifted parameters modulo the kernel. A valuation dominating the corresponding generic point of the reduction reads off the largest coefficient value on those series. The chain rule and the derivation bound for algebraic extensions then give the tangent estimate.

Use an integral projection onto the gradients of $Q$ at $\psi u$. The complementary directions are tangent by the core construction. The bracket vanishes on the projected gradients since $[Q,Q]\subseteq Q$. With $t=v(\psi(c))$, the estimate `bracket_bound` gives

```math
t\,v(\psi u([x,y]))\le\max(v(\psi u(x)),v(\psi u(y))).
```

The cleared relation gives $v(\psi u(f))\le t^m$. Take an ultrafilter tending to infinite precision. The elements with value eventually bounded by $t^d$ for each fixed $d$ form a prime closed under the bracket, contained in $P$ and containing both $Q$ and $f$. This contradicts maximality. This is `accessible_position` in [ClosedLimit](../lean/Gromov/CurvedNonlinear/Tools/ClosedLimit.lean).

## Reaching the prescribed prime

At a center $P\subsetneq G$ with Taylor map $T_P$ write $I=(T_P(Q))$ and $H=T_P(h)$. Suppose no power of $H$ belongs to $I$. This holds at $Q$ by evaluation at zero and at accessible centers by the preceding argument. Choose $m$ where $I:H^m$ stabilizes.

The denominator estimate `uniform_division` uses finitely many initial exponents generating the upward closure of the initial exponents of $I+(H^{m+1})$. Lift representatives to the universal series ring after clearing finite initial segments. Choose positive integral weights making the chosen initial term of each reduced representative strictly lightest. Take $c\in G\setminus P$ divisible by their initial coefficients. Scaling variables by the corresponding powers of $c$ allows division with unit initial coefficients after clearing a fixed power of $c$. The recursion is by weight. A remainder supported outside the initial exponents and their multiples vanishes on passing to the fraction field if the unscaled series belongs to the ideal.

Pull back $I:H^m$ by coefficient reduction followed by inverse scaling and take the quotient of the universal series ring by this pullback. In this quotient write $t$ for the image of the constant $c$ and $v$ for the forward scaled Taylor map. Both $t$ and $v(h)$ are regular. Uniform division provides $k$ such that $v(h)\mid t^a x$ implies $v(h)\mid t^k x$ for every $a$. Also $P\subsetneq v^{-1}((t))\subseteq G$. Adjoining $t^k/v(h)$ preserves the contraction of $(t)$ by descending on polynomial degree (`power_extension`).

Choose a valuation at a prime over $t$ avoiding the images of elements outside $G$, keeping $t$ nonzero. The real valued comparison with powers of $t$ preserves $v(h)\ne0$ because $t^k/v(h)$ is integral. Taking roots for the requested finite precision and completing gives an accessible center strictly above $P$ and still below or equal to $G$ (`controlled_point`, `advance_center`). Unions of chains retain accessibility since only finitely many elements are tested at once. A maximal accessible center must therefore be $G$. Equality $Q=G$ already gives contraction by constant terms.

## Application to the adjoint equations

Assume $n>0$ and $q>n(n+1)/2$. Apply the theorem to the polynomial ring in the symbol variables with the horizontal derivatives and the symbol partial derivatives. If a prime $G$ has nonzero symbol direction and its base fails the map-jet tests, there is no involutive prime below $G$ containing all the normal minors. Indeed, enlarge it to a maximal such involutive prime. Its base is a Taylor position of the original base, and hence fails the tests by the freedom theorem or by evaluation at the central position. The resulting boundedness contradicts the existing degeneration theorem. See [PhaseExclusion](../lean/Gromov/CurvedNonlinear/Tools/PhaseExclusion.lean), `phase_exclusion`.

A ray through a nonzero direction, including the zero multiple, over a point whose kernel is contained in the failed prime is also impossible for such a system of minors and involutive prime. Dominate at the failed prime by a valuation, normalize the direction and specialize (`no_cone_below`). In particular a moving minimal prime of multipliers of any prolonged system containing the adjoint equations, lying below the failed prime, would supply a forbidden conormal direction (`system_stable_below`).
