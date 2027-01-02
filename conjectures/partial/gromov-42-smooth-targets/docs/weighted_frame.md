# Weighted frames and characteristic directions

Assume a prime $P$ contains all adjoint multipliers but fails the $n+1$ map-jet tests. Here $n>0$ and $q>n(n+1)/2$. The [stationary frame](stationary_frame.md) provides the following data.

* $W$ is a maximal system subject to the multiplier restriction at $P$. The radical $Q$ of its multipliers is strictly contained in a stable ideal $J\subseteq P$.
* A differential point $p:R\to K$ has kernel $Q$, with valuation ring $\mathcal O$ containing $p(R)$ and center $J$ on $R$. Write $|x|$ for the multiplicative valuation. Its values can lie in an arbitrary ordered group. The commuting field derivatives satisfy $|D_i x|\le |x|$.
* There is a $p$-linear map $Y$ from rows to $K^d$, for $d>0$, killing $W$ and satisfying $Y(L_i w)=D_iY(w)+A_iY(w)$. Here $L_i$ prolongs a row. Write $y_u$ for the image of a value row prolonged along a word, where $u$ records its symmetric slot and the word. The $y_u$ span $K^d$. Write $|u|$ for the word length and $iu$ for the next prolongation.

The key constraint on this choice of center is `integral_observer`. A $p$-linear scalar map killing $W$ whose values on all these words belong to $\mathcal O$ takes every word into the maximal ideal. In particular no basis of coordinates can make all words integral and some word a unit in some coordinate.

## A scale detected at finite order

Pass to an algebraic closure of $K$ with an extension of the valuation. Separability extends the derivations and forces their commutators to vanish, since they vanish on $K$. The algebraic extension estimate `algebraic_bound` preserves $|D_i x|\le |x|$. Extend $Y$ and the matrices by the field embedding. The center on $R$ is unchanged. See [FrameExtension](../lean/Gromov/CurvedNonlinear/Tools/FrameExtension.lean).

Choose $N\ge d$ large enough that the words of length less than $N$ span. We seek a scalar $t$ with $0<|t|\le1$ and a basis from the shorter weighted columns
```math
Z_u=t^{|u|}y_u.
```
All columns of length at most $N$ must have integral coordinates. If $|t|<1$, some column of length exactly $N$ must have a unit coordinate.

First fix an unweighted basis $y_{u_1},\ldots,y_{u_d}$ of short words, and let $c_{wj}$ be the coordinates of $y_w$ for $|w|=N$. In the corresponding weighted basis, integrality at length $N$ is equivalent to
```math
|t|^{N-|u_j|}|c_{wj}|\le1\qquad\text{for all }w,j.
```
All exponents are positive. Each nonvacuous inequality gives an attained upper threshold by taking a root in $K$. Take the minimum together with $1$, then the maximum over the finitely many short bases. Choose $t$ attaining it.

At this scale choose a basis maximizing the absolute determinant among the short weighted columns. Cramer's rule makes every short weighted column integral in this basis. Since at least one short basis already gives integrality at length $N$, the new one does too. If $|t|<1$ and all length-$`N`$ coordinates were small, the threshold for this new basis would strictly exceed $|t|$, a contradiction. This uses only finite extrema. See [ColumnChart](../lean/Gromov/CurvedNonlinear/Tools/ColumnChart.lean), [PowerThreshold](../lean/Gromov/CurvedNonlinear/Tools/PowerThreshold.lean), [WeightedBasis](../lean/Gromov/CurvedNonlinear/Tools/WeightedBasis.lean) and [WordBasis](../lean/Gromov/CurvedNonlinear/Tools/WordBasis.lean).

## Reduction of the connection

Use the selected basis for the whole frame, including the derivative term in the change of connection. Continue to write $Y,y_u,A_i$ in the new coordinates. With $B_i=t A_i$, the product rule gives
```math
Z_{iu}=tD_iZ_u+B_i Z_u-|u|(D_i t)Z_u.
```
Some short $Z_u$ are the standard axes. Substitution of those words shows $B_i$ is integral, since $|iu|\le N$. The formula then proves integrality of all $Z_u$ by induction. If $|t|=1$, all unweighted word coordinates are integral and some are units. Applying `integral_observer` to these coordinates rules this out. Hence $|t|<1$, and the unit at length $N$ exists. See [Reframe](../lean/Gromov/CurvedNonlinear/Tools/Reframe.lean) and [ScaledRows](../lean/Gromov/CurvedNonlinear/Tools/ScaledRows.lean).

Reduce in an algebraic closure $k$ of the residue field, of characteristic zero. The derivations preserve both $\mathcal O$ and its maximal ideal and descend to derivations $\delta_i$ extended to $k$. With $C_i=\overline{B_i}$ and $z_u=\overline{Z_u}$ one gets
```math
z_{iu}=C_i z_u.
```
The $z_u$ include every axis, and some $z_w$ of length $N\ge d$ is nonzero.

The $L_i$ commute. Applying $Y$ to their commutator and using the spanning property gives
```math
D_iA_j-D_jA_i+[A_i,A_j]=0.
```
Put $a_i=D_i t/t$, which is integral, and $T_i(B)=D_iB-a_iB$. Then
```math
[B_i,B_j]=t O_{ij},\qquad O_{ij}=T_j(B_i)-T_i(B_j).
```
In particular the $C_i$ commute. See [FrameCurvature](../lean/Gromov/CurvedNonlinear/Tools/FrameCurvature.lean).

## A trace identity retains the derivatives

For $A=B_i$, $B=B_j$, $O=O_{ij}$ one has
```math
[A^{m+1},B]=t\sum_{r=0}^{m}A^r O A^{m-r}.
```
Multiply by $B^b$ and take traces. Cyclicity makes the left side zero. Cancel $t$ in the integral domain **before** reducing. After reduction, commutativity of $C_i,C_j$ and cyclicity make the $m+1$ summands equal. Characteristic zero gives
```math
\mathop{\mathrm{tr}}(C_i^m C_j^b\,\overline{O_{ij}})=0 \qquad(m,b\ge0).
```
By linearity one may replace the powers by any two polynomials in the respective matrices. See [CommutatorTrace](../lean/Gromov/CurvedNonlinear/Tools/CommutatorTrace.lean).

There is a common left eigenvector $v\ne0$ with $v C_i=\xi_i v$ and $\xi\ne0$. Indeed a row detecting a nonzero entry of $z_w$ survives a product of length $N\ge d$. Start with the entire row space. On the current invariant space, if the first matrix in the product has proper image, pass to that image. It is invariant by commutativity, its dimension has dropped by at least one, and the remaining product still acts nontrivially. This cannot continue through the entire product. At a surjective step the matrix is invertible there, so has a nonzero eigenvalue. Successively restricting to eigenspaces over $k$ supplies the common vector. See [LongProduct](../lean/Gromov/CurvedNonlinear/Tools/LongProduct.lean).

## Frobenius identity

Fix a pair $i,j$. There is a nonzero idempotent $P_{ij}$ commuting with both matrices and supported on their joint generalized eigenspace with eigenvalues $\xi_i,\xi_j$. To see this for one matrix, put $T=C_i-\xi_i I$ and write its characteristic polynomial as $X^m Q(X)$ with $Q(0)\ne0$. Cayley–Hamilton gives a polynomial $G$ in $T$ such that $T^m TG=T^m$. Then $e=I-(TG)^{m+1}$ is idempotent, $eT$ is nilpotent, and $ve=v$. Multiply the two commuting idempotents to obtain $P_{ij}$. By the trace identity,
```math
\mathop{\mathrm{tr}}(P_{ij}\overline{O_{ij}})=0.
```
See [SpectralProjection](../lean/Gromov/CurvedNonlinear/Tools/SpectralProjection.lean).

Write $P'=P_{ij}$. For any $X$ commuting with $P'$ and any derivative $\delta$, differentiating $(P')^2=P'$ gives $P'(\delta P')P'=0$ and hence $\mathop{\mathrm{tr}}((\delta P')X)=0$. This also applies to $X=I$. Since $P'(C_i-\xi_i I)$ is nilpotent,
```math
\mathop{\mathrm{tr}}(P'C_i)=\xi_i\mathop{\mathrm{tr}}(P'),\qquad
\mathop{\mathrm{tr}}(P'\delta C_i)=(\delta\xi_i)\mathop{\mathrm{tr}}(P').
```
The corresponding equations hold for $j$. The trace of $P'$ is its positive rank in characteristic zero. Dividing by this trace in the equation for $\overline{O_{ij}}$ gives
```math
\delta_i\xi_j-\delta_j\xi_i=\overline{a_i}\xi_j-\overline{a_j}\xi_i .
```
This argument allows multiple eigenvalues and nontrivial Jordan blocks. See [EigenDerivative](../lean/Gromov/CurvedNonlinear/Tools/EigenDerivative.lean) and [ResidueFrame](../lean/Gromov/CurvedNonlinear/Tools/ResidueFrame.lean).

## Back to the adjoint equations

Let $\bar p:R\to k$ denote reduction of $p$. Set $`y_{ij}=v z_{(\{i,j\},\varnothing)}`$, where the empty word means no prolongation. If all $y_{ij}$ vanished, $v$ would kill every $z_u$ and thus every axis. These values therefore give a nonzero symmetric array.

Apply $Y$ to each adjoint equation. Multiplying by $t$ and reducing retains its first-order part. For every polynomial vector $c$ with $\sum_r c_r U^r_j=0$ identically for all $j$, the combination with coefficients $c_r$ has no first-order part and can be reduced directly, without multiplying by $t$. Pairing with $v$ gives both sets of equations
```math
\sum_{i,j}\bar p(U^r_j)\xi_i y_{ij}=0,\qquad
\sum_{r,i,j}\bar p(c_r H^r_{ij}) y_{ij}=0.
```
Thus the normal minors vanish on the entire ray $\lambda\xi$. Its ideal in $R[\zeta]$ is prime by polynomial evaluation in one indeterminate over $k$. To verify closure under the horizontal Poisson bracket, take $F,G$ in this ideal and evaluate at $\zeta=\lambda\xi$. Write $F_j=\partial_{\zeta_j}F$ at that point. Differentiating in $\lambda$ gives $\sum_j F_j\xi_j=0$. Applying $\delta_i$ to the vanishing equation therefore gives
```math
(D_i F)(\bar p,\lambda\xi)=-\lambda\sum_j F_j\delta_i\xi_j.
```
The term containing $\delta_i\lambda$ has dropped out by the first identity. The same holds for $G$. Consequently
```math
\{F,G\}(\bar p,\lambda\xi)
=-\lambda\sum_{i,j}F_iG_j(\delta_i\xi_j-\delta_j\xi_i)
=-\lambda\sum_{i,j}F_iG_j(\overline{a_i}\xi_j-\overline{a_j}\xi_i)=0.
```
The last equality uses both radial derivative identities. See [`frobenius_integrable` and `ray_bracket`](../lean/Gromov/CurvedNonlinear/Tools/Hyperplane.lean).

The base kernel is $J\subseteq P$ and $\xi\ne0$, contradicting [`no_cone_below`](bracket_position.md).

This proves `no_bad_prime` in [FrameSymbol](../lean/Gromov/CurvedNonlinear/Tools/FrameSymbol.lean). The finite-test theorem and the manifold construction now give [infinitesimal inversion](../../../solved/gromov-42-infinitesimal-inversion/PROOF.md).
