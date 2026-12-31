# Kružík–Riva 2.1. Hydrostatic pressure loads in nonlinear elastic membranes

The additive pressure shift in [Kružík–Riva, Conjecture 2.1](https://arxiv.org/abs/2504.15864) fails for the authors’ cubic material at every positive pressure. The [Lean statement](lean/MembranePressure/Statement.lean) quantifies over all admissible densities and pressures. A single such example disproves it.

## Statement and scope

Let $W : \mathbb{R}^{3\times 3} \to (-\infty,+\infty]$ be continuous and satisfy the growth and orientation hypotheses of Kružík–Riva with exponent $p \ge 3$ and constants $c_1, c_2 > 0$:

$$
W(F) = +\infty \iff \det F \le 0, \qquad W(F) \ge c_1 |F|^p - c_2,
$$

and for every $\delta > 0$ there exists $C_\delta > 0$ such that $W(F) \le C_\delta(1 + |F|^p)$ whenever $\det F \ge \delta$. Given a constant pressure $\pi \in \mathbb{R}$ (with $\pi > -c_1$ when $p = 3$), put

$$
W^\pi(F) := W(F) + \pi \det F, \qquad (W^\pi)_0(\xi) := \inf_{a \in \mathbb{R}^3} W^\pi(\xi \mid a) \quad (\xi \in \mathbb{R}^{3\times 2}).
$$

The authors identify the $\Gamma$-limit of the rescaled 3D membrane energies as $\mathcal{E}^\pi_{\mathrm{mem}}(y) = \int_S \mathcal{Q}(W^\pi)_0(\nabla' y(x'))\,dx'$, where $\mathcal{Q}$ is the quasiconvex envelope. Conjecture (2.1) (p. 15; Eq. (0.1), p. 4) asserts that there exists a constant $c_\pi \in \mathbb{R}$ such that

$$
\mathcal{Q}(W^\pi)_0(\xi) = \mathcal{Q}W_0(\xi) + c_\pi \qquad \text{for all } \xi \in \mathbb{R}^{3\times 2}.
$$

In Lean, [Quasiconvexity.lean](lean/MembranePressure/Quasiconvexity.lean) defines Morrey quasiconvexity (`IsQuasiconvex`) on $Q = (0,1)^2$ against $C^1_c(Q; \mathbb{R}^3)$ test maps (`IsTestMap`) and defines two operations.

- `quasiconvexEnvelope f ξ`: $\sup\{ g(\xi) \mid g : \mathbb{R}^{3\times 2} \to \mathbb{R}\text{ measurable, locally bounded and quasiconvex},\; g \le f \}$;
- `quasiconvexCellEnvelope f ξ`: $\inf_{\varphi \in C^1_c(Q;\mathbb{R}^3)} \int_Q f(\xi + \nabla\varphi(x))\,dx$.

The first operation defines the envelope in the formal statement. The [paper](docs/membrane_pressure.pdf) discusses the choice of test class. The cell expression is a separate upper bound. The formal minimizer comparisons use gradient fields and affine competitors. They do not formalize the full Sobolev admissible class.

## Proof sketch

The cubic example has density

   $$
   W_{\mathrm{KR}}(F) := \frac{|F_1|^3 + |F_2|^3 + |F_3|^3}{3} + \frac{1}{\det F} \quad (\det F > 0).
   $$

A constant shift would have to agree with the change in the minimum bulk energy. At large in-plane stretches, the third column can instead accommodate a prescribed determinant at vanishing cost. This forces the shift to agree with the change in the minimum of the volumetric term alone. The [strict inequality between these changes](lean/MembranePressure/ThermodynamicGap.lean) rules out a constant shift.

[`not_kruzikRivaConjecture`](lean/MembranePressure/KruzikRivaModel.lean) gives the disproof. [`not_kruzikRivaConjectureFor_isotropicDensity`](lean/MembranePressure/IsotropicModel.lean) gives an isotropic quartic example at every nonzero pressure.

[The pressure-gap calculation and affine competitors](https://github.com/adambetka2/solved-conjectures/blob/fab21a14ccd53e8ca947eadc1c8bb86bb11f5e92/conjectures/solved/kruzik-riva-membrane-pressure/PROOF.md#proof) are detailed in the original derivation.

## Papers

The additional results in these manuscripts, including the clamped disk analysis, are paper arguments outside the Lean verification.

- [Membrane pressure](docs/membrane_pressure.pdf) · [LaTeX](docs/membrane_pressure.tex)
- [Clamped disk buckling](docs/clamped_pressure.pdf) · [LaTeX](docs/clamped_pressure.tex)

## Verification

Run `lake build MembranePressure` and `sh scripts/verify.sh kruzik-riva-membrane-pressure` from the repository root. The axiom audit covers 40 registered declarations and permits only `propext`, `Classical.choice` and `Quot.sound`.
