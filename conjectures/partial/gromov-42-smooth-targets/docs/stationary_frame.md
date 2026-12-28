# Stationary systems of finite rank

Assume $n>0$, $q>n(n+1)/2$ and let $P$ be a prime containing the multiplier ideal and failing the map-jet tests. Choose a maximal differential row system $W$ containing the adjoint equations with its multipliers in $P$. The radical $Q$ of the multipliers of $W$ is prime by the [maximal system argument](simple_systems.md).

## Support

[Exclusion of a moving prime](bracket_position.md) gives stability of $Q$. Thus $Q$ is contained in the differential core of $P$. This inclusion is strict. The core fails the tests by the tracked Taylor position theorem, whereas $Q$ is unbounded by `Extension.bad_component`. See [StableSupport](../lean/Gromov/CurvedNonlinear/Tools/StableSupport.lean).

If $J$ is any stable ideal strictly containing $Q$, adjoining all $J$-multiples of rows strictly enlarges $W$. Therefore a multiplier $b$ of the enlarged system lies outside $P$. For every word in the prolongations of a value row, some power of the same $b$ takes this word into $W$ plus the $J$-multiples. The power can depend on the word. This is `support_collapse`.

## Fraction field

Let $p$ map the coefficient ring $R$ into a differential field $K$ with kernel contained in $P$. The horizontal derivatives must intertwine with the given derivatives on $K$. Over $K$ form the symbol module of the original adjoint equations and let $A$ be its annihilator in $K[\xi]$. Its contraction to $R[\xi]$ contains the original symbol annihilator and is homogeneous by separate lifting at each degree. The radical of this contraction is closed under the Poisson bracket by the formalized Noetherian involutivity theorem for first-order deformations.

If some $\xi_i$ had no power in $A$, a prime above $A$ in $K[\xi]$ would give a direction with nonzero $i$-th coordinate over an extension field of $K$. Homogeneity puts the contraction inside the prime of the entire ray through that direction. Take a minimal prime of the radical inside this ray ideal. It is involutive, contains the normal minors and vanishes on the whole ray. This contradicts `no_cone_below`. See `symbol_nilpotent` in [SymbolField](../lean/Gromov/CurvedNonlinear/Tools/SymbolField.lean).

All monomials of sufficiently high degree thus annihilate the symbols. Lifting a monomial in a single slot expresses the corresponding row modulo the equations as a sum of strictly lower rows. Induction proves finite dimension of the quotient by the extension of $W$ (`finite_row_space`).

Now take $K$ to be the fraction field at $Q$. Contraction shows that a nonzero value row survives. In coordinates the quotient map gives an additive function $Y$ on rows, linear with respect to $p$, with $Y(W)=0$. The vectors obtained from all words on value rows span $K^d$ with $d>0$. There are matrices $A_i$ satisfying

$$Y(L_i w)=D_i Y(w)+ A_i Y(w),$$

where $L_i$ denotes row prolongation. See [RowFrame](../lean/Gromov/CurvedNonlinear/Tools/RowFrame.lean).

## A valuation with the same kernel

There exists $f\notin Q$ in every stable prime $J$ with $Q\subsetneq J\subseteq P$. Take the product of denominators for the matrix entries, the initial vectors, and the inverse of one nonzero coordinate of a word. If $f\notin J$ then the local ring at $J/Q$ contains these entries. It is preserved by differentiation, hence contains all word coordinates. Dominate this local ring by a valuation. Modulo its maximal ideal, `support_collapse` forces every word to vanish since $b\notin P$ is a unit. The selected coordinate is also a unit, a contradiction.

Choose a minimal stable prime above $Q+(f)$ inside the core of $P$. The [monotone valuation](valued_cones.md) at this center avoids $f$. Its kernel is stable, lies between $Q$ and $P$, and so must equal $Q$. Applying the fraction-field construction again yields `stationary_frame` in [IntegralObserver](../lean/Gromov/CurvedNonlinear/Tools/IntegralObserver.lean). It gives a positive-dimensional system with commuting field derivatives satisfying $|D_i x|\le |x|$ and a valuation centered at a stable ideal strictly above $Q$ and contained in $P$. The [weighted frame argument](weighted_frame.md) now produces the contradiction at this center.
