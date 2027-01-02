# Buoso–Freitas · Clamped rectangles and an extension to cuboids

Among all open rectangles of fixed area (or fixed perimeter), the square uniquely minimizes both the first Dirichlet biharmonic (vibrating clamped plate) eigenvalue $\Lambda_1$ and the first clamped buckling eigenvalue $\Lambda_{\mathrm{buck}}$. Among all open three-dimensional rectangular cuboids of fixed volume (or fixed surface area), the cube uniquely minimizes the first Dirichlet biharmonic eigenvalue $\Lambda_1^{(3)}$. Each area/volume inequality is proved with an explicit quantitative stability deficit.

[Buoso–Freitas, §3](https://arxiv.org/abs/1908.06483) concerns the vibrating rectangle. The buckling, cuboid and quantitative estimates below are stated separately. See the [variational definitions](lean/ClampedPlate/Statement.lean).

## Statement and scope

For $d \ge 2$ and positive side lengths $a = (a_1, \dots, a_d) \in (0, \infty)^d$, let
```math
\Omega_a = \prod_{i=1}^d \left(-\frac{a_i}{2}, \frac{a_i}{2}\right) \subset \mathbb{R}^d.
```
Define the first Dirichlet biharmonic (clamped vibrating plate) eigenvalue and the first clamped buckling eigenvalue via their Rayleigh quotients on $C_c^\infty(\Omega_a)$ (dense in $`H_0^2(\Omega_a)`$):
```math
\Lambda_1(\Omega_a) = \inf_{\substack{u \in C_c^\infty(\Omega_a) \\ \int_{\Omega_a} u^2 > 0}} \frac{\int_{\Omega_a} (\Delta u)^2 \, dx}{\int_{\Omega_a} u^2 \, dx}, \qquad \Lambda_{\mathrm{buck}}(\Omega_a) = \inf_{\substack{u \in C_c^\infty(\Omega_a) \\ \int_{\Omega_a} |\nabla u|^2 > 0}} \frac{\int_{\Omega_a} (\Delta u)^2 \, dx}{\int_{\Omega_a} |\nabla u|^2 \, dx}.
```

Write $\Lambda_1(a, b) = \Lambda_1(\Omega_{(a,b)})$, $\Lambda_{\mathrm{buck}}(a, b) = \Lambda_{\mathrm{buck}}(\Omega_{(a,b)})$, and $\Lambda_1^{(3)}(a, b, c) = \Lambda_1(\Omega_{(a,b,c)})$.

Lean uses compactly supported smooth test functions. Passing to the equivalent $H^2_0$ formulation uses density. Each comparison below is between the original box and the indicated square or cube.

## Proof sketch

[Rescaling](lean/ClampedPlate/Rescaling.lean) transfers the Rayleigh quotients to a fixed box. Reflection splits the test functions into parity classes. In the even class, averaging over coordinate permutations separates a symmetric part from the remainder. The [harmonic mean inequality](lean/ClampedPlate/HarmonicGap.lean) controls their cross terms. [Fourier estimates](lean/ClampedPlate/FourierEngine.lean) and [spectral bounds](lean/ClampedPlate/SpectralBounds.lean) control the other components. The resulting deficits vanish only when the side lengths coincide.

## Lean results

The namespace is `ClampedPlate`.

| Theorem | File | Statement |
| --- | --- | --- |
| `harmonic_mean_symmetry_gap` | [HarmonicGap.lean](lean/ClampedPlate/HarmonicGap.lean) | Abstract finite-family harmonic-mean symmetry-gap inequality for weights $c_i > \phi$. |
| `clampedPlate2D_isochoric_stability` | [VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean) | `ClampedPlate2DIsochoricStability`: $\Lambda_1(\sqrt{ab},\sqrt{ab}) + \frac{7}{2}\pi^4(a^{-4}+b^{-4}-2(ab)^{-2}) \le \Lambda_1(a,b)$. |
| `clampedPlate2D_isochoric` | [VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean) | `ClampedPlate2DIsochoric`: $\Lambda_1(\sqrt{ab},\sqrt{ab}) \le \Lambda_1(a,b)$ with equality iff $a = b$. |
| `clampedPlate2D_isoperimetric` | [VibratingPlate.lean](lean/ClampedPlate/VibratingPlate.lean) | `ClampedPlate2DIsoperimetric`: $\Lambda_1(\frac{a+b}{2},\frac{a+b}{2}) \le \Lambda_1(a,b)$ with equality iff $a = b$. |
| `clampedBuckling2D_isochoric_stability` | [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean) | `ClampedBuckling2DIsochoricStability`: $\Lambda_{\mathrm{buck}}(\sqrt{ab},\sqrt{ab}) + \frac{1}{12}\pi^2(a^{-2}+b^{-2}-2(ab)^{-1}) \le \Lambda_{\mathrm{buck}}(a,b)$. |
| `clampedBuckling2D_isochoric` | [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean) | `ClampedBuckling2DIsochoric`: $\Lambda_{\mathrm{buck}}(\sqrt{ab},\sqrt{ab}) \le \Lambda_{\mathrm{buck}}(a,b)$ with equality iff $a = b$. |
| `clampedBuckling2D_isoperimetric` | [BucklingPlate.lean](lean/ClampedPlate/BucklingPlate.lean) | `ClampedBuckling2DIsoperimetric`: $\Lambda_{\mathrm{buck}}(\frac{a+b}{2},\frac{a+b}{2}) \le \Lambda_{\mathrm{buck}}(a,b)$ with equality iff $a = b$. |
| `clampedPlate3D_isochoric_stability` | [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean) | `ClampedPlate3DIsochoricStability`: $\Lambda_1^{(3)}(g,g,g) + \frac{5}{18}\pi^4(a^{-4}+b^{-4}+c^{-4}-3g^{-4}) \le \Lambda_1^{(3)}(a,b,c)$. |
| `clampedPlate3D_isochoric` | [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean) | `ClampedPlate3DIsochoric`: $\Lambda_1^{(3)}(g,g,g) \le \Lambda_1^{(3)}(a,b,c)$ with equality iff $a = b = c$. |
| `clampedPlate3D_isoperimetric` | [VibratingCuboid.lean](lean/ClampedPlate/VibratingCuboid.lean) | `ClampedPlate3DIsoperimetric`: $\Lambda_1^{(3)}(s,s,s) \le \Lambda_1^{(3)}(a,b,c)$ with equality iff $a = b = c$. |

[Detailed proof sketch](docs/plate_estimates.md)

## Verification

Run `lake build ClampedPlate` and `sh scripts/verify.sh clamped-plate` from the repository root. The axiom audit covers 10 registered declarations and permits only `propext`, `Classical.choice` and `Quot.sound`.
