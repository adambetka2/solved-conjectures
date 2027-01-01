# Magnetic trial state

## Statement fixed 26 December 2026

Use the [Wilson transfer kernel](../../../lean/MassGap/VolumeGap/TransferKernel.lean) with spatial side 4. On this slice write $S=\sum_p\tau(U_p)$ with $\tau$ the normalized trace, $\nu$ for spatial product Haar probability, $`Z_s=\int e^{bS}\,d\nu`$, $d\pi=e^{bS}d\nu/Z_s$, and $f=\sqrt{d\pi/d\nu}$. Write $Z$ for the single-link normalizer at $b$, $u=Z'(b)/Z(b)$, and
```math
J(X,Y)=\int\prod_{e} k_b(X_e,(gY)_e)\,dg,\quad
r(X)=E_{\pi(Y)} J(X,Y),\quad A=E_\pi r,\quad
B(X,Y)=J(X,Y)-r(X)-r(Y)+A.
```
Here $k_b(x,y)=\exp(b\tau(xy^{-1}))/Z$ and $gY$ is the usual gauge transformation. Set
```math
D_\pi=E_{\pi^3}B(X,Y) J(Y,Z') B(X,Z'),\qquad C=Z_s Z^{192}.
```
The [Lean statements](../lean/SquareGap/Range/MagneticTest.lean) are the following.

1. For all $b\ge0$ each of the 192 spatial plaquettes satisfies $E_\pi\tau(U_p)\ge u$.
2. For all $b\ge0$, $A\ge1+768u^6$.
3. For every real $b$, $`\int f^2\,d\nu=1`$ and the [trial quantities](cubic_moment.md) obey $a=CA$ and $D=C^3D_\pi$.
4. For $b\ge0$ and every positive time unit, if $D_\pi\le3(1+768u^6)^3/1000$, the full physical gap admits a common positive lower bound at every integer spatial side at least 5760.

The [12 December archive](https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/spatial-perimeter67-2026-12-12) uses the same lower estimate on a trial denominator in a second moment argument. Here the plan uses [the maximum principle](normalized_weights.md) after reflecting the spatial section in the third direction. Then apply the positive quadratic form of the normalized electric kernel to a test orthogonal to the constant and to $S$. An upper bound for the full $D_\pi$ is still needed at the proposed couplings.

## Derivation

The spatial result needs the three-dimensional Gibbs law. A four-dimensional bound at equal coupling cannot simply be substituted. Translate and cycle the coordinate axes to move a marked face to the plane of directions 0 and 2 at $(0,0,1)$. Split the third coordinate into two pairs of layers, $(0,1)$ and $(3,2)$. The two joining sets of vertical links can both be fixed to the identity by acting on layers 2 and 3. Product Haar measure on the remaining links is preserved for every choice of joining links. Invert the internal vertical links in the reflected half. The [action identity](../lean/SquareGap/Range/SliceAction.lean) is
```math
S=H(X)+H(Y)+\sum_{i=1}^{64} U_i(X)\cdot U_i(Y).
```
Each half has 80 links. The marked face is one of the dot products. The kernel formed by the other 63 factors is positive since multiplication by an exponential of a Gram kernel preserves positivity. Apply [the normalized comparison](normalized_weights.md) with weight $\exp(b H)$ to reduce the marked coefficient, then take the one-sided derivative. Translation and cycling give the result for every face. At $b=0$ integrate an exposed link directly.

Write $P$ for the integral operator with kernel $J$ on product Haar measure. Its quadratic form is positive by conjugating the Wilson operator with multiplication by $1/f$. For gauge-invariant functions the gauge integration can be removed by a change of variables. Each face has four distinct links. [Integrating them](../lean/SquareGap/Range/ElectricModes.lean) one by one against the normalized link density gives
```math
P1=1,\quad P S=u^4 S,\quad E_\nu S=0,\quad E_\nu S^2=48.
```
For the last equality a pair of different faces has a link in just one member, and each diagonal term is $1/4$. For any continuous $w$, positivity applied to $d\pi/d\nu-w$ gives
```math
A\ge 2 E_\pi P w - E_\nu[wP w].
```
Set $w=1+4uS$ and use $E_\pi S\ge192u$. This yields $A\ge1+768u^6$ for the full electric kernel, with no truncation.

Finally $K(X,Y)=C f(X) f(Y) J(X,Y)$. The kernel after projection away from $f$ on both sides is $C f(X)f(Y) B(X,Y)$. The cost identity follows on moving each factor $f^2$ into the probability measure. The separate sufficient bound in item 4 follows from the [cubic moment test](cubic_moment.md).

The theorems are `Cubic.magnetic_bound`, `Cubic.electric_bound`, `Cubic.normalization` and `Cubic.electric_gap`. All four use only propext, Classical.choice and Quot.sound. The last theorem is conditional on the displayed upper bound.
