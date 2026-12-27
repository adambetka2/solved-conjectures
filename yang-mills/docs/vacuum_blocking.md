# Vacuum energy under spatial blocking

**Partial result.** At any $\beta\ge0$, spatial packet variation has an explicit cost above the Wilson vacuum. A single block can miss a physical excitation entirely. Testing all right-angle turns detects every nonzero continuous vacuum-orthogonal state. The proof gives no uniform lower bound on how much the turns detect.

All theorem names below are in `YMMassGap.VacuumBlock`. The starting point is [PR 34](https://github.com/adambetka2/solved-conjectures/pull/34), commit `f69117b8`, with its [normalized SU(2) packets](../lean/MassGap/QuantumRigidity/SU2ElectricPacket.lean). The time step here is the [gauge-averaged Wilson transfer](../lean/MassGap/VolumeGap/TransferOperator.lean#L601) on a finite periodic spatial torus. No identification with a continuous-time electric Hamiltonian is assumed.

## Target and definitions

Let $T$ be that transfer on the real product-Haar space of an $a\times b\times c$ torus, with all side lengths positive. Write $K$ for its kernel, $\lambda>0$ for its top eigenvalue and $\Omega$ for its actual positive unit vacuum. For continuous real $\psi$ set
$$
E(\psi)=\|\psi\|_2^2-\langle\psi,T\psi\rangle/\lambda.
$$
This dimensionless form vanishes on the vacuum. On a unit eigenvector with eigenvalue $\lambda_i$ it equals $1-\lambda_i/\lambda$. The physical mass question requires control of $-\log(\lambda_i/\lambda)$ divided by the time spacing, as spatial volume grows and the cutoff is removed.

Choose $k$ disjoint ordered pairs of links. For each pair independently, use the change of variables
$$
R_u:(x_1,x_2)\mapsto (x_1u,u^{-1}x_2).
$$
It preserves product Haar measure and the ordered product $x_1x_2$. The [general theorem](../lean/MassGap/QuantumRigidity/WilsonBlocking.lean#L163) allows any pairs. The examples and the overlap theorem use adjacent links. For $u\in SU(2)^k$ put
$$
w_m(u)=\prod_i\chi_m(u_i)^2,\quad
\chi_m(v)=\frac{(1+v_0)^m}{\sqrt{\int(1+z_0)^{2m}\,dz}},\quad
A_m h(x)=\int w_m(u)h(R_u x)\,du.
$$
All Haar measures are probabilities. The squared residual after fitting one vacuum amplitude at each center $x$ is
$$
V_{P,m}(\psi)
=\int dx\min_{t\in\mathbb R}\int w_m(u)
       |\psi(R_u x)-t\Omega(R_u x)|^2\,du
=\|\psi\|^2-\int \frac{[A_m(\Omega\psi)]^2}{A_m(\Omega^2)}\,dx .
$$
[least_squares and Sampling.total](../lean/MassGap/QuantumRigidity/VacuumVariance.lean) justify the minimum and the integral identity. At $m=0$ the fit averages over the whole fiber of fixed products and fixed outside links. At positive $m$ the packet localizes the fit around each center. A state is **discarded** here precisely when $A_m(\Omega\psi)(x)=0$ at every center. This is a stronger condition than orthogonality to the vacuum.

## Cost for superpositions

Put $d(v)=\sqrt{2(1-v_0)}$, the Euclidean chord from the identity, and
$$
M=\int w_m(u)\exp\left(4\beta\sum_i d(u_i)\right)\,du.
$$
For all continuous real $\psi,g$, `wilson_blocking` gives
$$
\lambda V_{P,m}(\psi)
\le M\left[\lambda(\|\psi\|^2+\|g\|^2)-2\langle\psi,Tg\rangle\right].
$$
The mixed term is evaluated with the full transfer. No invariance of a retained subspace under $T$ is assumed. The choices $g=\psi$ and $g=T\psi/\lambda$ give [excitation_cost and contraction](../lean/MassGap/QuantumRigidity/WilsonBlocking.lean#L195),
$$
V_{P,m}(\psi)\le 2M E(\psi),\qquad
V_{P,m}(\psi)\le M(\|\psi\|^2-\|T\psi\|^2/\lambda^2).
$$

**Where the vacuum cancels.** Rotating one pair changes the temporal part of the Wilson exponent by at most $2\beta d(u_i)$, uniformly in the next time slice and the gauge variables. The spatial half-action change is independent of the next slice. Integrating the reverse comparison against $\Omega$ and using $T\Omega=\lambda\Omega$ cancels this spatial factor exactly. Thus [row_bound](../lean/MassGap/QuantumRigidity/WilsonBlocking.lean#L130) gives
$$
\frac{K(x,y)}{\Omega(x)}
\le \exp\left(4\beta\sum_i d(u_i)\right)
       \frac{K(R_u x,y)}{\Omega(R_u x)}.
$$
For the general [comparison](../lean/MassGap/QuantumRigidity/VacuumVariance.lean#L150), test the least-squares fit with $t=g(y)/\Omega(y)$ and integrate against $K(x,y)\Omega(y)/\Omega(x)$, of mass $\lambda$. Apply the row estimate and Haar invariance. Expanding the resulting square and using symmetry and the vacuum equation gives the displayed two-function inequality.

**Where the coupling remains.** For $m=0$, `haar_cost` yields $V_{P,0}\le2e^{8\beta k}E$. For positive $m\ge16\beta^2 k^2$, [penalty_bound](../lean/MassGap/QuantumRigidity/PacketCost.lean#L115) gives $M\le4e$. The scalar estimate uses $z=(1+v_0)/2$ and $p_n=\int z^n$. PR 34's recurrence implies $p_m/p_{2m}\le4$. For $s^2\le m$ we have $z^m e^{s d(v)}\le e$ by completing the square. For $k>0$, convexity bounds the joint exponential by the average of $e^{4\beta k d(u_i)}$ over the $k$ coordinates. This avoids multiplying a fixed constant once per link pair.

Consequently [packet_cost and discarded_cost](../lean/MassGap/QuantumRigidity/WilsonBlocking.lean#L231) give
$$
E(\psi)\ge \frac{V_{P,m}(\psi)}{8e},\qquad
A_m(\Omega\psi)=0\ \Longrightarrow\
\begin{cases}
\langle\Omega,\psi\rangle=0,\\
E(\psi)\ge \|\psi\|^2/(8e),\\
\|T\psi\|^2/\lambda^2\le(1-1/(4e))\|\psi\|^2 .
\end{cases}
$$
The constants are independent of the total spatial volume and coupling. The resolution and thus the discarded subspace depend on $k,\beta$. The cutoff is sufficient. There is no optimality claim.

## Which excitations are seen?

Take a single corner in directions 0 then 1 at any vertex, with all sides at least two.

* [physical_discarded](../lean/MassGap/QuantumRigidity/BlockStates.lean#L75) gives a nonzero continuous gauge-invariant discarded state for each $m$ and $\beta$. The construction uses a transverse plaquette in directions 0 and 2. Its state is a function of the plaquette trace divided by $\Omega$. [packet_null](../lean/MassGap/QuantumRigidity/PacketModes.lean) constructs the function by annihilating the finitely many polynomial moments of the translated squared packet.
* [physical_retained](../lean/MassGap/QuantumRigidity/BlockStates.lean#L110) gives one nonzero continuous gauge-invariant vacuum-orthogonal state for each $\beta$ with **zero loss for every degree**. It is the vacuum times the centered trace of the plaquette through the blocked corner. Its ratio to the vacuum depends only on the preserved product and untouched links. This rules out a positive multiple of the entire vacuum-orthogonal norm as a lower bound for this single loss.

[overlap](../lean/MassGap/QuantumRigidity/CornerOverlap.lean#L199) tests the six ordered positive-direction turns per vertex. For every real $\beta$, every $m\ge0$ and each nonzero continuous vacuum-orthogonal state, some turn somewhere on the torus has strictly positive loss. This result holds for all positive side lengths.

If every loss vanished, $\psi/\Omega$ would be invariant under every corner rotation by a unit quaternion with real part zero. The packet has positive weight there. Two turns sharing only their first edge give, by a commutator, a rotation of that edge alone. Every unit quaternion is such a commutator. Take a square root and factor it into two unit quaternions with zero real part. Their commutator is the square of the product. Independent single-edge rotations make $\psi/\Omega$ constant, contradicting nonzero vacuum orthogonality.

## What remains open

Strict detection supplies no quantitative lower bound. In particular, rotations with real part zero have squared packet density $4^{-m}/p_{2m}$. The exact commutator argument uses only positivity at those rotations. It would be expensive to turn this argument directly into a norm inequality at growing $m$.

A next target is a quantitative comparison using overlapping turns at angles typical of the packet, with the cost accumulated across scales. It must control collective excitations whose variation is distributed over many links. Summing the individual inequalities alone loses a factor equal to the number of turns. No lower bound uniform in physical units or [continuum construction](../statement/clay-statement/ClayProblem.lean#L24959) follows here.

[Mihajlovic, sections 28 and 35](https://arxiv.org/pdf/2611.11534#page=176) separates fixed deleted sectors from collective control for a Hamiltonian comparison. [Shabir, Gunara and Faizal](https://arxiv.org/abs/2612.30552) leave uniform Wilson estimates open. The arguments above use the discrete Wilson transfer directly. No claim of literature priority is made.

## Reproducing the checks

The 30 public theorem roots use only `propext`, `Classical.choice` and `Quot.sound`. Lean's default and paranoid kernels accepted the export. Both con-leche and con-ron accepted the 41,384-declaration closure in verified mode.

The scoped build and export can be replayed from the repository root with Bash or Zsh. The export checks every public theorem in the six modules, including the obstruction and overlap statements.

```sh
lake build +MassGap +MassGap.QuantumRigidity
d=yang-mills/lean/MassGap/QuantumRigidity
files=("$d"/{VacuumVariance,PacketCost,WilsonBlocking,PacketModes,BlockStates,CornerOverlap}.lean)
roots=($(awk '/^theorem / {print "YMMassGap.VacuumBlock." $2}' "${files[@]}"))
export_file=$(mktemp)
lake env "$(lean --print-prefix)/bin/leanexport" MassGap.QuantumRigidity.CornerOverlap -- "${roots[@]}" > "$export_file"
uv run python scripts/audit.py export "$export_file" "${roots[@]}"
lake check --from-export "$export_file" --paranoid
rm -- "$export_file"
```
