# Normalized Wilson weights

## Statement fixed 26 December 2026

Write $\tau$ for the half trace, $`Z(b)=\int\exp(b\tau)\,d\mathrm{Haar}`$, $m=Z'/Z$, and $k_b(x,y)=\exp(b\tau(xy^{-1}))/Z(b)$. The [statements](../lean/SquareGap/Range/FieldTest.lean) ask for three inequalities.

1. For a periodic four-dimensional SU(2) Wilson cube of side $2K$, $K\ge2$, at any $b\ge0$, change any selected plaquette coefficients separately to values $r_p\in[0,b]$. With every factor normalized by its own Haar integral, the new partition function is at most the original one.
2. With the original action, $E_b\tau(U_p)\ge m(b)$ at every plaquette.
3. For $0\le a\le b$, $k_b-k_a$ has nonnegative quadratic form on every finite sample with arbitrary real coefficients.

The [12 December archive](https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/spatial-perimeter67-2026-12-12) uses the single-link multiplier comparison via representation coefficients for a plaquette estimate. The repository has an [angular comparison](../../../lean/MassGap/ScaleAnomaly/RoughPlaquettes.lean), an [earlier bound](../../../lean/MassGap/ScaleAnomaly/RoughClusters.lean) by $\log Z(b)/b$ for positive $b$, and a [spherical maximum principle](../../../lean/MassGap/Opposite/Sphere.lean). The plan is to apply the maximum principle to the Laplace transform of an arbitrary continuous signed weight on a compact probability space, then take a boundary derivative or apply the result to a discrete signed measure. These are inputs for estimating normalized partition functions and the trial denominator. The requested coupling range for the physical gap remains the [separate target](wilson_range.md).

## Checked derivation

For continuous $w$ and $U$ on a compact space with finite measure, with values in $\mathbb R$ and SU(2) respectively, put $`F(v)=\int w(x)\exp(v\cdot U(x))\,d\mu(x)`$. Extend the sphere calculation in [Opposite](../../../lean/MassGap/Opposite/Sphere.lean) to this signed integral. Averaging $F(v+ra)$ over a Haar unit quaternion $a$ gives $Z(r)F(v)$. The function $v\mapsto Z(|v|)$ satisfies the same identity. A positive maximum of $F(v)-cZ(|v|)$ strictly inside a ball is impossible since $Z(r)>1$ for positive $r$. Thus any upper bound $c$ on the normalized transform at the boundary holds throughout.

Apply this to a plaquette conjugated by an independent Haar variable. The boundary inequalities are the angular comparisons already proved in the repository. Move one angular factor at a time into the ball, leaving an arbitrary choice of angles on the remaining plaquettes. This proves `Ball.mixed_bound`. For the singleton estimate put $r=b+h$, with $-b< h<0$. The inequality
```math
1+hE_b\tau(U_p)\le E_b\exp(h\tau(U_p))\le Z(b+h)/Z(b)
```
gives `Ball.plaquette_bound` by taking the left derivative. At zero use the product Haar integral directly.

For the third result, multiplying a positive kernel by $`\exp(b\,U(x)\cdot U(y))`$ preserves positivity. Expand the exponential in powers, using the four coordinates to prove positivity at each degree and an integrable majorant to sum. Take two copies with opposite coefficients and rotate $U$ on the second copy by a fixed group element. Positivity says the mixed quadratic integral is at most the unrotated one. The maximum principle extends this comparison to any smaller normalized coupling. Counting measure gives `Ball.multiplier_bound`. The stronger product version can be used with continuous functions on the spatial slice.

Each statement passed an independent comparison with the definitions, and the Lean axiom reports contain only propext, Classical.choice and Quot.sound. These inequalities leave the [trial cost](magnetic_trial.md) to estimate.
