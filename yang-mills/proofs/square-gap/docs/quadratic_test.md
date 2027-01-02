# Quadratic magnetic test

## Statement fixed 26 December 2026

Keep [the magnetic trial](magnetic_trial.md) and [the target interval](wilson_range.md). On the periodic $4^3$ spatial section with product Haar probability $\nu$, let $S$ be the sum of the 192 spatial plaquette half traces and $D=S^2-48$. Use the [normalized electric kernel](../lean/SquareGap/Range/MagneticTest.lean) $J_b$ with gauge projection, writing $`P_b f(X)=\int J_b(X,Y)f(Y)\,d\nu(Y)`$. Set $u=\rho_1(b)$, $v=\rho_2(b)$ for the [Wilson character ratios](character_tails.md). The [Lean statements](../lean/SquareGap/Range/QuadraticTest.lean) prescribe these identities and inequalities.

* The third and fourth Haar moments of $S$ are $0$ and $6900$.
* For every $b>0$ there is a continuous real gauge invariant $w$ with $P_b w=D$ and
```math
\int wD\,d\nu=B(b)=\frac{12}{v^4}+\frac{4296}{u^8}+
                        \frac{72}{u^6}+\frac{216}{u^6v}.
```
* For every $b\ge0$, with $\pi$ the magnetic law at $b$,
```math
A=\int J_b(X,Y)\,d\pi(X)d\pi(Y)\ge
F(b)=1+768u^6+\frac{((192u)^2-48)_+^2}{B(b)}.
```
The last summand is zero for $b=0$.
* At every $b\ge0$ and for every time unit $a>0$, $D_\pi\le3F(b)^3/1000$ in [the magnetic test](magnetic_trial.md) implies a common positive full physical gap for all integer spatial sides at least 5760.

This is one part of the upper and lower bounds needed for a start of the thermal iteration. The fixed cutoff in the operator estimate is time three. The proposed argument splits the square into equal-face terms, pairs with disjoint links and pairs sharing a link. In the shared-link terms it separates the constant and second character with respect to the common link. The [December archive](https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/spatial-perimeter67-2026-12-12) compares the magnetic mean using one-plaquette electric modes. The quadratic inverse is intended to keep the collective contribution from pairs without enumerating spin networks. The estimate for the numerator $D_\pi$ at the requested couplings remains open.

## Explicit thresholds

The denominator test has a natural scale for the numerator. The [threshold statements](../lean/SquareGap/Range/MagneticThreshold.lean) fix the following consequences, using the fourth convergent of each of the first two consecutive Bessel ratios. For $0\le a\le b$, $F(a)\le F(b)$. In particular
```math
b\ge3/2\ \Longrightarrow\ 3F(b)^3/1000\ge 861/10000,\qquad
b\ge11/5\ \Longrightarrow\ 3F(b)^3/1000\ge1617/10 .
```
Both right sides are rounded down from the rational comparison. This states how large a numerator the criterion can tolerate. An upper estimate on the actual numerator is a separate requirement.

## Derivation

[SharedLink](../lean/SquareGap/Range/SharedLink.lean) embeds the spatial faces in one layer of the spacetime lattice. Two different faces have at most one common link. Each link has four incident faces. Relative to a fixed face there are twelve others sharing a link and 179 with disjoint links.

Write $\tau_p$ for the half trace and $H_{pq}=\tau_p\tau_q-\mathbf1_{p=q}/4$. Then $D=\sum_{p,q}H_{pq}$ with ordered pairs. Against a function supported on the links of $p,q$, every term $H_{rs}$ with a new face $r$ or $s$ integrates to zero. A new face has an exposed link since at most three other faces occur. If it is repeated, its conditional second moment is $1/4$. For $p\ne q$, the surviving pairs against $H_{pq}$ are exactly $(p,q)$ and $(q,p)$. [HaarSupport](../lean/SquareGap/Range/HaarSupport.lean) uses this also for the average of $H_{pq}$ in a common link. Thus
```math
E_\nu[\tau_pD]=0,\qquad E_\nu[H_{pp}D]=1/16,\qquad
E_\nu[H_{pq}D]=1/8\quad (p\ne q).
```
Hence $E_\nu D^2=4596$ and $E_\nu S^4=4596+48^2$.

For a common link $e$, put $M=E_e H_{pq}$ with Haar expectation in that link. Each trace with $U_e=z$ takes the form $z\cdot a$ for a unit quaternion $a$ depending on the remaining links. [Polarization](../lean/SquareGap/Range/ElectricQuadratic.lean) of the degree-two character formula gives
```math
\int (z\cdot a)(z\cdot c) k_b(x,z)\,dz
=v (x\cdot a)(x\cdot c)+(1-v)(a\cdot c)/4 .
```
Here $k_b$ is the normalized single-link density. For distinct $p,q$ at the shared link, $M=(a\cdot c)/4$. Integrating its square in one link exclusive to $p$ gives $E_\nu M^2=1/64$. Hence $E_\nu[MD]=2E_\nu[MH_{pq}]=1/32$.

[ElectricProduct](../lean/SquareGap/Range/ElectricProduct.lean) integrates one link at a time after removing the gauge average on invariant test functions. [JointInverse](../lean/SquareGap/Range/JointInverse.lean) integrates the shared link first. The three inverse images of $H_{pq}$ are
```math
\frac{H_{pp}}{v^4},\qquad \frac{H_{pq}}{u^8},\qquad
\frac{H_{pq}-(1-v)M}{u^6 v}
```
for equal, disjoint and adjacent faces respectively. Pair their sum $w$ with $D$. This gives
```math
B=192\left(\frac1{16v^4}+\frac{179}{8u^8}+
                           12\frac{v+3}{32u^6v}\right).
```
Apply the [variational inequality](magnetic_trial.md) to $1+4uS+t w$ with $`t=((192u)^2-48)_+/B`$. The cross term vanishes by symmetry of $P_b$ and $`E_\nu D=E_\nu SD=0`$. The linear contribution uses $E_\pi S\ge192u$. For the quadratic one integrate $(S-192u)^2\ge0$. At zero use the constant test.

[ThresholdOrder](../lean/SquareGap/Range/ThresholdOrder.lean) uses $`a_j(b)\ge b/(2(j+2)+b\,U_{j+1}(b))`$ on consecutive ratios $a_j=I_{j+2}/I_{j+1}$. Here $U_j$ is the upper rational bound [from the angular estimate](angular_error.md). The monotonicity of $F$ uses $u=a_0$, $v=a_0a_1$ and the monotonicity of both ratios on $b\ge0$.

The endpoints are `Cubic.action_moments`, `Cubic.square_inverse`, `Cubic.square_floor`, `Cubic.square_gap`, `Cubic.floor_order` and `Cubic.cost_threshold`. Lean reports only propext, Classical.choice and Quot.sound. The independent statement check confirmed all six statements. The gap implication requires the numerator inequality.
