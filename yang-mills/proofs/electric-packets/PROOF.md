# Local dimension for an SU(2) plaquette

Write $t(u)=\tfrac12\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}u$ and use Haar probability on SU(2). Let $W$ be the span of $D$ continuous real orthonormal functions, invariant under left translation. Suppose a normalized state $f(u,x)$ belongs to $W$ in the link $u$. The other variables $x$ may determine both the coefficients of $f$ and the three remaining links of a plaquette.

**Theorem.** Let $\delta$ be the mean of $1-t(AuB^{-1}C^{-1})$ against $f^2$. If the fibre mass and deficit are integrable, then for every integer $m\ge0$
```math
m\delta\le1\quad\Longrightarrow\quad (m+2)^3\le32D^2.
```
([`plaquette_product_cutoff_dim`](../../lean/MassGap/QuantumRigidity/SU2ElectricPacket.lean#L599))

## Proof

**1. Haar moments.** In quaternion coordinates $t=u_0$. Write $I_j=\int(1+t)^j$. The three left rotation fields satisfy $X_it=-u_i$ and $X_iu_i=t$. Differentiate Haar invariance, apply it to $u_i(1+t)^j$ and sum over $i$. Since $\sum_i u_i^2=1-t^2$,
```math
I_0=1,\qquad (j+3)I_{j+1}=(2j+3)I_j.
```
For $p_j=2^{-j}I_j$, induction using $(j+3)(2j+3)^2\le4(j+2)^3$ gives $(j+2)^3p_j^2\le8$. (`packetMoment_step`, `scaledMoment_cubic`)

**2. Evaluation.** For an orthonormal basis $\phi_i$ of $W$, the squared norm of evaluation at $u$ is $\sum_i\phi_i(u)^2$. Left translation acts isometrically on $W$, so this sum is constant. Its integral is $D$. Thus $h(u)^2\le D\int h^2$ for every $h\in W$. (`diagonal_eq_dim`, `synth_eval_bound`)

**3. The plaquette.** Integrate $1-m(1-t)/2\le((1+t)/2)^m$ against $h^2$. The upper bound from step 2 gives
```math
(1-Dp_m)\int h^2\le\frac m2\int(1-t)h^2.
```
Cyclicity of trace moves $B^{-1}C^{-1}A$ to the left of $u$. Apply the translated inequality on each fibre and integrate over $x$. Then $Dp_m\ge1-m\delta/2\ge1/2$. Step 1 gives the claim. (`plaquette_product_deficit_bound`)

## Electric energy

The same recurrence and inversion symmetry give the normalized packet used in the [link comparison](../link-energy/PROOF.md). For $K(f)=\sum_i\int|X_i f|^2$,
```math
\chi_m=\frac{(1+t)^m}{\sqrt{I_{2m}}},\qquad
\int t\chi_m^2=\frac{2m}{2m+3},\quad
\int u_i\chi_m^2=0,\quad K(\chi_m)=\frac{3m^2}{4m+1}.
```
For a normalized real wave with continuous axis derivatives and $\delta=\int(1-t)f^2$, integrating $X_i(u_if^2)$ gives $3(1-\delta)=-2\sum_i\int u_ifX_if$. Cauchy–Schwarz and $1-t^2\le2(1-t)$ give $9(1-\delta)^2\le8\delta K(f)$. (`packet_dirichlet`, `radial_uncertainty`)

## Limits

The dimension bound requires a measured deficit. It gives no sufficient cutoff for time evolution.
