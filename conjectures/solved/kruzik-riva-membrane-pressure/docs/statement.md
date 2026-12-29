# Kružík–Riva Conjecture (2.1): Statement and scope

Locked before formal proof against the published journal version and arXiv preprint.

## Primary source

M. Kružík and F. Riva, *The Effects of Pressure Loads in the Dimension Reduction of Elasticity Models*, *Journal of Nonlinear Science* **36**, 37 (2026), [DOI 10.1007/s00332-026-10254-y](https://doi.org/10.1007/s00332-026-10254-y), [open author reprint](https://library.utia.cas.cz/separaty/2026/MTR/kruzik-0648729.pdf) (Eq. (0.1) p. 4; Eqs. (1.3a)–(1.3c) p. 7; Theorem 1.2 & Eq. (1.21) pp. 10–11; Conjecture (2.1) & Sect. 2.1 pp. 15–16). Preprint: [arXiv:2504.15864v2](https://arxiv.org/abs/2504.15864) (28 Nov 2025; membrane hypotheses are numbered (1.8a)–(1.8c) and the membrane theorem is Theorem 1.4).

## Exact statement

Let $W : \mathbb{R}^{3\times 3} \to (-\infty,+\infty]$ be a continuous stored-energy density satisfying the membrane hypotheses (1.3a)–(1.3c) of Kružík–Riva (2026, p. 7) with exponent $p \ge 3$ and constants $c_1, c_2 > 0$:

- **(1.3a)** $W(F) = +\infty \iff \det F \le 0$;
- **(1.3b)** $W(F) \ge c_1 |F|^p - c_2$ for all $F \in \mathbb{R}^{3\times 3}$;
- **(1.3c)** for every $\delta > 0$ there exists $C_\delta > 0$ such that $W(F) \le C_\delta(1 + |F|^p)$ whenever $\det F \ge \delta$.

For a constant hydrostatic pressure intensity $\pi \in \mathbb{R}$ (with $\pi > -c_1$ when $p = 3$), define the pressure-modified 3D density and its dimensional reduction:

$$
W^\pi(F) := W(F) + \pi \det F, \qquad (W^\pi)_0(\xi) := \inf_{a \in \mathbb{R}^3} W^\pi(\xi \mid a) \quad (\xi \in \mathbb{R}^{3\times 2}),
$$

where $(\xi \mid a) \in \mathbb{R}^{3\times 3}$ appends $a$ as the third column. By Theorem 1.2 (Eq. (1.21)), the $\Gamma$-limit of the rescaled 3D membrane energies $\frac{1}{h} I_h^{0,\pi}$ as thickness $h \to 0$ is

$$
\mathcal{E}^{\pi}_{\mathrm{mem}}(y) = \int_S \mathcal{Q}(W^\pi)_0(\nabla' y(x'))\,dx' \quad (\partial_3 y = 0),
$$

where $\mathcal{Q}$ denotes the quasiconvex envelope (citing Dacorogna 2008).

**Conjecture (2.1) (Kružík–Riva 2026, p. 15; also Eq. (0.1), p. 4).** There exists a constant $c_\pi \in \mathbb{R}$ such that

$$
\mathcal{Q}(W^\pi)_0(\xi) = \mathcal{Q}W_0(\xi) + c_\pi \qquad \text{for all } \xi \in \mathbb{R}^{3\times 2},
$$

and consequently the minimizers of $\mathcal{E}^\pi_{\mathrm{mem}}$ do not depend on $\pi$.

In Section 2.1 (p. 15), the authors test this conjecture formally on the explicit $p = 3$ density

$$
W_{\mathrm{KR}}(F) := \begin{cases}
\dfrac{|F_1|^3 + |F_2|^3 + |F_3|^3}{3} + \dfrac{1}{\det F}, & \det F > 0, \\[6pt]
+\infty, & \det F \le 0.
\end{cases}
$$

## Physical significance and mechanism of failure

Kružík and Riva proved that constant hydrostatic pressure enters non-additively in von Kármán plate theories ($\alpha \ge 2$), while reducing to a mere additive constant in Kirchhoff bending theories ($\alpha \in [1,2)$). Their conjecture extrapolated the Kirchhoff independence downward to the membrane regime ($\alpha = 0$).

The refutation reveals why the membrane regime behaves differently from Kirchhoff bending in compressible elasticity:

- In Kirchhoff bending ($\alpha \in [1,2)$), limiting deformations are Sobolev isometries ($\nabla' y^T \nabla' y = I$), which freeze the in-plane area element $|\partial_1 y \wedge \partial_2 y| = 1$ pointwise and force the optimal thickness stretch $a_3(\pi)$ to be spatially uniform.
- In a compressible membrane ($\alpha = 0$), the in-plane deformation gradient $\xi = \nabla' y$ is unconstrained. At small or equilibrium stretches, the membrane minimizes the full 3D Gibbs potential $m(\pi) = \inf_{d>0}(e(d) + \Phi(d) + \pi d)$ combining elastic deformation and volume change. At large in-plane stretches $|\xi_1 \wedge \xi_2| \to \infty$, the third column $a_3 \sim d / |\xi_1 \wedge \xi_2| \to 0$ vanishes while maintaining any prescribed positive Jacobian $d$, decoupling the volumetric potential $v(\pi) = \inf_{d>0}(\Phi(d) + \pi d)$ from the out-of-plane elastic cost.
- Because the minimum of a strictly increasing deformation cost plus volumetric potential shifts strictly less under positive pressure than the volumetric potential alone ($m(\pi) - m(0) < v(\pi) - v(0)$ for $\pi > 0$), no single constant $c_\pi$ can shift $\mathcal{Q}W_0$ to $\mathcal{Q}(W^\pi)_0$ across both regimes. Under negative pressure ($\pi < 0$), thickening $a_3 \propto |\xi|$ makes $\pi \det(\xi \mid a)$ drive $\mathcal{Q}(W^\pi)_0(\xi) - \mathcal{Q}W_0(\xi) \to -\infty$ as $|\xi| \to \infty$.
- Consequently, uniform hydrostatic pressure shifts the equilibrium in-plane stretch $\gamma(\pi)$ of a stress-free membrane (compression $\gamma(\pi) < 1$ under $\pi > 0$, dilation $\gamma(\pi) > 1$ under $\pi < 0$), so the minimizers of $\mathcal{E}^\pi_{\mathrm{mem}}$ genuinely depend on $\pi$ for every $\pi \neq 0$.
