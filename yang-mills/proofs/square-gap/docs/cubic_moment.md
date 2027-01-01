# Cubic moment test

## Statement fixed 26 December 2026

Use the [Wilson kernel](../../../lean/MassGap/VolumeGap/TransferKernel.lean) $K$ on the $4^3$ spatial section and its product Haar probability $\nu$. For a continuous real trial function $f$ with $\int f^2=1$, set $h=Kf$, $a=\langle f,h\rangle$, $b=\langle h,h\rangle$, $c=\langle h,Kh\rangle$ and
```math
C(x,y)=K(x,y)-h(x)f(y)-f(x)(h(y)-a f(y)),\qquad
D=\int\langle C(x,\cdot),K C(x,\cdot)\rangle\,d\nu(x).
```
The [Lean statements](../lean/SquareGap/Range/CubicTest.lean) ask for the following.

1. For all real couplings, $D=Z(4,4,4,3)-3c+3ab-a^3$.
2. For all nonnegative couplings, $Z(4,4,4,3)-\lambda_0^3\le D$.
3. For all nonnegative couplings and every positive time unit, if such an $f$ satisfies $D\le3a^3/1000$, the full physical gap has a common positive lower bound for all integer spatial sides at least 5760.

A trial function need not be gauge invariant or nonnegative. The [12 December archive](https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/spatial-perimeter67-2026-12-12) uses a compression for the squared moment. Here the cubic moment is intended for the [adjacent-time test](adjacent_times.md) and its estimate remains open at the target couplings. Expand the two centered rows against the quadratic form, and use positivity to bound $b$ and $c$ by $\lambda_0 a$ and $\lambda_0 b$.

## Checked reduction

[KernelMoments](../lean/SquareGap/Range/KernelMoments.lean) and [CenteredRows](../lean/SquareGap/Range/CenteredRows.lean) identify the third moment with an iterated integral and prove the first identity. In the proof one writes $R_x=K(x,\cdot)-h(x)f$ and $t=h-af$. Then $C_x=R_x-f(x)t$, $`\int f(x) R_x\,d\nu(x)=t`$ and
```math
\int\langle R_x,K R_x\rangle\,d\nu(x)= Z(4,4,4,3)-2c+ab,\quad
\langle t,Kt\rangle=c-2ab+a^3.
```
[TrialProjection](../lean/SquareGap/Range/TrialProjection.lean) bounds the quadratic form by $\lambda_0$ times the squared norm. Apply positivity to $K$ on the pencil $s f+h$. Its discriminant gives $b^2\le ac$. With $c\le\lambda_0 b$ this implies $b\le\lambda_0 a$, including when $b=0$. Hence
```math
3c-3ab+a^3\le 3(\lambda_0-a)\lambda_0 a+a^3
=\lambda_0^3-(\lambda_0-a)^3\le\lambda_0^3.
```
If the trial inequality holds, $Z(4,4,4,3)\le1.003\lambda_0^3$. Together with $Z(4,4,4,4)\ge\lambda_0^4$ this gives the adjacent-time bound $4\log(1.003)\le3/250$.

The three statements are proved by `Cubic.identity`, `Cubic.compression` and `Cubic.trial_gap`. The last is conditional on the trial inequality. The [numerical test](slice_experiments.md) on the shortest loops omits higher electric sectors.
