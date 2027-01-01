# A correction threshold for local heating in a prescribed magnetic saddle

## Abstract

One noisy measurement precedes one bounded change to a magnetic field. We ask when the power reaching every collector window of half-width $h$ is at most $Jh$, uniformly as the window and the transverse diffusion length shrink together. For a prescribed line source and a one-dimensional family of field errors we obtain an exact threshold. Above it, a policy using only the two extreme commands suffices. Below it, one report conceals an adverse state for each command. In that state some window receives at least $G\sqrt h$ of the power. Whether equality suffices depends on the density at the source edge. The command has units of length in the field normalization. A conversion to coil current and a finite material heat limit require additional inputs.

## 1. Question and relation to prior work

An experimental motivation is the adjustment of divertor thermal footprints by trim and control coils at [Wendelstein 7-X](https://publikationen.bibliothek.kit.edu/1000194647/183907350). In [SPARC simulations](https://iopscience.iop.org/article/10.1088/1741-4326/aec96f/meta), reducing a core error harmonic can increase peak divertor loading. Those studies distinguish several objectives that a single correction might serve. We isolate one of them, control of the largest local window average at fixed total input.

Three distinctions delimit the problem.

- [Veksler et al.](https://arxiv.org/abs/2602.24049) optimize peak load and captured power numerically in a chosen stellarator equilibrium. [Chen, Lu and Xu](https://arxiv.org/abs/2612.29363) relate a first-exit magnetic flux imbalance to saddle-orbit actions. Our output is a heat measure for a forced transport equation with four exits.
- [Paul, Hudson and Helander](https://arxiv.org/abs/2108.06328) study how transport reflects magnetic topology. [Drivas, Ginsberg and Grayer](https://arxiv.org/pdf/2210.09968) obtain temperature estimates in fields with invariant tori. Here the local field has open trajectories, and the observable is power landing in shrinking windows.
- Quadratic concentration is a classical [sublevel-set estimate](https://arxiv.org/pdf/math/0311013). Indistinguishability is standard in [optimal recovery with errors](https://arxiv.org/abs/2004.00192). The question is whether the same interval of bad commands governs every admitted weak solution and every sufficiently resolved landing at positive diffusion length.

## 2. Source, transport and measurement

### Magnetic coordinates

Fix $0< m<1$, $D=1+m^2$, $\ell,L>0$ and bend $0< k\le K$. Write $\alpha=(1-m)/D$, $\gamma=(1+m)/D$. For $U\ge0$ an unknown $\chi\in[-U,U]$ and a command $u$ change the offsets by

$$
 A=A_0+\alpha\chi,\qquad Z=Z_0+\gamma\chi,\qquad |u|\le I\le I_{\max}.
$$

The map from physical coordinates $(x,y)$ to the transport rectangle $[-R,R]\times[-Q,Q]$ is

```math
\begin{aligned}
 X_0&=x+my+A+mZ-u,&Y_0&=y-mx+mA-Z+u,\\
 z&=X_0+Y_0,&d_k(z)&=(\sin(kz)/k-z)/2,\\
 X&=X_0+d_k(z),&Y&=Y_0+d_k(z).
\end{aligned}
```

Use the branch $\cos(kz)>0$. The field label is $\lambda=XY$. With normalization $G_B>0$ the prescribed field is $B=G_B(\partial_y\lambda/D,-\partial_x\lambda/D,\ell)$. On the line $y=L$ write $x=s$, $d_0=A_0+(L+Z_0)m$, $c_0=L+mA_0-Z_0$. Then $X_0=d_0+\chi-u+s$ and $Y_0=c_0-\chi+u-ms$. The label along the source is

$$
 \lambda_s(s)=\tfrac14\left[\left(\frac{\sin(kz)}k\right)^2-(X_0-Y_0)^2\right].
$$

Normalize the incident power to one. The law of $s$ is that of $\epsilon b T^p+wV$, where $T$ is uniform on $[0,1]$, $V$ is uniform on $[-1,1]$, and $\epsilon$ is an equiprobable sign, all independent. Here $p$ is a nonnegative integer, $T^0=1$, and $0< b\le w$. The support has radius $r_s=b+w$. Both terms spread deposition along the same line. We prescribe the same law at every command.

### Weak balance and collectors

Let $a_0>0$ be a transverse diffusion length, $`a=\sqrt D\,a_0`$, $\theta=1/(\ell^2 D)$, $\mathcal Z=X\partial_X-Y\partial_Y$ and $D_\pm=\partial_X\pm\partial_Y$. Set

$$
 H^2=1-k^2(X+Y)^2,\quad
 r=[1+\theta(X^2+Y^2-k^2(X+Y)^4/2)]^{-1}.
$$

The [test operator](../lean/Fusion/Transport/Island.lean) is

$$
 \mathcal L=H^2r\mathcal Z^2
 -(k^2r+2\theta r^2H^4)(X^2-Y^2)\mathcal Z
 +a^2\left[\tfrac12(D_-^2+H^2D_+^2)-k^2(X+Y)D_+\right].
$$

A steady outcome consists of a finite nonnegative measure $\mu$ on the cell and four finite nonnegative face measures $\nu_i$. For every $C^2$ test on the plane require integrability and

```math
 \sum_i\int f\,d\nu_i=\mathbb E[f(X,Y)]+\int\mathcal L f\,d\mu . \qquad (1)
```

The expectation uses the bent source. The constant test gives unit total exit mass. This is an occupation and exit measure formulation of the kind used by [Henrion, Junca and Velasco](https://arxiv.org/abs/2101.06009). The argument uses existence and allows multiple outcomes.

Only the $X=\pm R$ faces feed the two collectors. A landing pairs the face coordinate with the height of first contact on the corresponding plane. Its first marginal is the face measure. For sign $\sigma=\pm1$ the calibrated map on the plane $x=\sigma D_c$ is $\psi_\sigma(y)=\sigma X(\sigma D_c,y)Y(\sigma D_c,y)/R$. A landing is resolved at $h$ if the face coordinate and $\psi_\sigma(y)$ differ by at most $a_-h/2$ almost everywhere, where $a_->0$ bounds the registration slope from below. Appendix A states the geometry restrictions. For every admitted state and command, steady outcomes exist and every such outcome admits resolved landings, including the ideal continuation.

### What the report tells the controller

Fix $E\ge0$. For a compatible pair $(\chi,y)$ the decoder obeys $|\widehat\chi(y)-\chi|\le E$. We also require that **for each** $q\in\mathbb R$ **one** report is compatible with every state in $[q-E,q+E]\cap[-U,U]$. This second condition supplies the lower bound. An upper error bar alone does not imply it. The report space is arbitrary and the decision rule need not be continuous.

## 3. Exact threshold

Let $g(s)$ be the derivative of the source label at $\chi=u=0$. Define

```math
 t=-\frac{g(-r_s)+g(r_s)}{2(1+m)},\qquad
 f=\frac{g(-r_s)-g(r_s)}{2(1+m)},\qquad
 I_* = f+\min(E,U-|t|).
```

The threshold is signed. If it is negative the criterion below already holds at zero command range. The installed range can also be too small to reach it.

**Theorem ([critical_current](../lean/Fusion/Geometry/CurrentPolicy.lean)).** Under Appendix A and the report assumptions, fix $k$ and $I$. There exist $J,C,h_0>0$ such that for every $0< h\le h_0$ and $0< Ca_0\le h$ a policy with $|u(y)|\le I$ guarantees mass at most $Jh$ in every closed window of half-width $h$ on either collector, for all compatible states, steady outcomes and resolved landings, if and only if

```math
 \boxed{ I>I_*\quad\text{or}\quad (p>0\ \text{and}\ I=I_*) .} \qquad (2)
```

In the feasible case the same policy works at every scale. Otherwise there are $G,C,h_0>0$ and a single report such that each command admits a compatible state for which every permitted outcome at every such scale places at least $G\sqrt h$ in some open window on the positive collector. The window center can depend on the outcome. The state can depend on the command.

### Proof

**Geometry.** At fixed command and state, differentiation gives

$$
 \lambda_s'(s)=g(s)+(1+m)(u-\chi),\qquad
 -2\le\lambda_s''(s)=\tfrac12[(1-m)^2\cos(2kz)-(1+m)^2]\le-2m .
$$

Thus $f>0$ and the label has a stationary point on the source precisely when $\lvert u-\chi-t\rvert\le f$. If $\lvert u-\chi-t\rvert\le f-v$ for $v>0$, the zero lies at least $(1+m)v/2$ from each edge. If $\lvert u-\chi-t\rvert\ge f+v$, the slope magnitude is at least $(1+m)v$. See [focal_shape](../lean/Fusion/Geometry/CurrentFold.lean).

**Transport.** We use the following two conclusions of [peak_transfer](../lean/Fusion/Geometry/HotSpot.lean). For fixed $v\ge0$ the bounds hold uniformly at sufficiently small $h$ with $Ca_0\le h$. The constants may depend on $v$.

| Separation | Power conclusion | Allowed margin |
|---|---|---|
| $\lvert u-\chi-t\rvert\ge f+v$ | Every closed window on either plate has mass at most $Jh$. | $v>0$, also $v=0$ if $p>0$ |
| $\lvert u-\chi-t\rvert\le f-v$ | Some open window on the positive plate has mass at least $G\sqrt h$. | $v>0$, also $v=0$ if $p=0$ |

For example, the [upper estimate](../lean/Fusion/Geometry/Peak.lean) permits

```math
 J=\begin{cases}
 1024 R a_+/((1+m)vw),&p=0,\ v>0,\\
 128 R a_+/(mbw),&p>0,\ v\ge0.
 \end{cases}
```

The first bound deteriorates as the margin closes. Neither constant is asserted optimal. The scale cutoffs $C,h_0$ are existential.

Here is the estimate behind the scale dependence. Put $S_0=R^2+Q^2$, $\mathcal B=(1+\theta S_0)^2S_0$ and $W=[1+((\lambda-q)/d)^2]^{-1}$. For $0< d\le S_0$ and $32\mathcal B a^2\le d^2$, [localized_power](../lean/Fusion/Transport/LocalizedPower.lean) gives

```math
 \left|\sum_i\int W\,d\nu_i-\mathbb E W\right|
 \le 7\mathcal B (a/d)^2\,\mathbb E W . \qquad (3)
```

To see why the error is relative, write $N=X^2+Y^2$ and $P=2S_0-N-k^2N^2$. The bend restriction gives $0\le P\le2S_0$. Since $\mathcal Z\lambda=0$, the parallel part annihilates $W$. The [two pointwise bounds](../lean/Fusion/Transport/HeatWeight.lean) under the scale restriction are

$$
 \mathcal L(PW)\le-\frac{2NW}{(1+\theta S_0)^2},
 \qquad |\mathcal L W|\le 7(a/d)^2 NW.
$$

Test (1) with $PW$. The exit integral is nonnegative and the input is at most $2S_0\mathbb E W$, so $`\int NW\,d\mu\le\mathcal B\mathbb E W`$. Testing again with $W$ proves (3). An absolute error independent of $\mathbb E W$ could dominate the signal as the window shrinks.

With slope bounded away from zero, a band of label width $O(h)$ has preimage length $O(h)$. At a stationary point the length can be of order $\sqrt h$. For $p>0$ the fraction of arm parameters that reach within distance $s'$ of the outer edge is at most $s'/b$ on that arm, since $1-T^p\ge1-T$. This supplies the missing factor at endpoint contact. For $p=0$ one arm retains positive one-sided density there.

Equation (3) alone gives no lower bound for a particular face. The [interior and endpoint estimates](../lean/Fusion/Transport/InteriorStrip.lean) use a smooth label cutoff and a positive lower bound for the share reaching the positive face on the padded source. The error is controlled on the same local mass scale. Finally the registration slope and resolution condition compare each physical window with face bands of width proportional to $h$. These are the inputs to the two bounds above. The linked Lean modules give the full estimates.

**Decision.** Write $`z_*=\min(E,U-|t|)`$. Use $q=\widehat\chi(y)$ when $E\le U-|t|$, otherwise $q=0$. Choose $u=-I$ if $q+t\ge0$ and $u=I$ otherwise. Then $`\lvert u-\chi-t\rvert\ge I-z_*`$. The upper bound applies with $`v=I-I_*`$ whenever (2) holds.

Conversely, if $`z_*\ge0`$, use the common report at $-t$. For each command project $u$ onto $`[-z_*,z_*]`$ and take that projection as $\chi+t$. If $`z_*<0`$, use the state nearest $-t$ and a compatible report. In both cases $`\lvert u-\chi-t\rvert\le\max(0,I-z_*)`$. Failure of (2) permits the lower bound with $`v=f-\max(0,I-z_*)`$. For small enough $h$, $G\sqrt h>Jh$. Choosing $a_0$ small enough to meet both scale restrictions contradicts any proposed uniform bound, even for policies that vary with resolution. See [focal_sensing](../lean/Fusion/Geometry/OffsetPolicy.lean). ∎

## 4. One comparison of diagnostics

Consider [four observation experiments](../lean/Fusion/Geometry/CoilLine.lean) with the same unknown offset. Measure the field in units of $G_B$. For the two field measurements use a common total error budget $\sigma_e$. The [normal scan](../lean/Fusion/Geometry/Scan.lean) covers a rectangle centered at the origin and every $|u|\le I_{\max}$. It allows one shared bias plus bounded pointwise errors whose budgets sum to $\sigma_e$.

| Report | Exact error $E$ |
|---|---:|
| Offset itself | $0$ |
| One field projection along $(1,m)/\sqrt D$ at the origin | $`\sqrt D\,\sigma_e`$ |
| Normal component throughout the scan | $\sigma_e/\alpha$ |
| No observation | $U$ |

The offsets leave the bend phase unchanged. The entire normal trace changes by $\alpha\chi$, so a constant error can hide that change at every sample. The rotated sensor sees $\chi/\sqrt D$. Repeating a measurement under independent centered noise is a different experiment.

For every $0< m<1$, $L,\ell>0$, source order and nonnegative continuation tolerances, [coil_design](../lean/Fusion/Geometry/CoilHierarchy.lean) constructs configurations with $|t|< U/2$. For $0<\sigma_e\le\alpha U/2$ these satisfy

```math
 0< I_*^{\rm full}< I_*^{\rm rotated}< I_*^{\rm scan}< I_*^{\rm fixed}< I_{\max}.
```

Indeed $1/\alpha>\sqrt D$ and both instrument errors are at most $U/2$. The assertion of existence matters. The inequalities between scalar errors alone do not ensure that the required detector and source fit on the same apparatus. The construction permits $A_0=0$, $Z_0=L(1-m^2)/D$, $c_0=2m^2L/D$, $U=c_0/16$, $b=w=U/2$, and $I_{\max}=4U$. The remaining geometry is chosen to satisfy the clearance conditions for a positive interval of bends. See [CoilDesignTarget](../lean/Fusion/Geometry/CoilDesign.lean).

## 5. Scope of the result

Equation (2) concerns the existence of a finite uniform bound. A finite bound may exceed a specified material limit. The limit takes $a_0$ to zero together with $h$. A fixed positive registration error also limits how far a physical measurement can follow this scaling. No conversion to amperes, temperature evolution or equilibrium stability follows from (2).

The source measure is decisive. In the [prescribed field](../lean/Fusion/Geometry/Magnet.lean), $\partial_x\lambda=-D B_y/G_B$. A stationary point on the source is therefore a tangency. An independent deposition can supply positive power per unit length there. A bounded field-aligned flux crossing the line has a factor $|B_y|/|B|$. If its normalized density is bounded by a constant times $|\lambda_s'|$, changing variables on each of at most two monotone branches gives incident mass $O(d)$ in every label band of half-width $d$. This observation concerns a different input law. The Lean theorem uses the prescribed source in §2.

Before applying the threshold, one would have to establish how much power enters each label band as the command changes. For example, [FIREFLY, §2.1](https://arxiv.org/pdf/2604.11497) launches field lines at a mesh boundary and applies cross-field displacements. Such a model does not by itself imply the line-source law used here. The present analysis makes no prediction for a particular discharge.

## Appendix A. Admissibility and first contact

This appendix spells out [peakRange](../lean/Fusion/Geometry/Peak.lean). Choose positive $R,Q,D_c,B_c$, continuation tolerances $0\le\delta< R$, $0\le\eta< Q$, and stretch limit $V_c>1$. Let $F,T\ge0$ bound $|A|,|Z|$, with $|A_0|+\alpha U\le F$ and $|Z_0|+\gamma U\le T$. Require $K(R+Q)\le1/2$. Set $\Delta=K^2(R+Q)^3/12$. The [cell constraints](../lean/Fusion/Geometry/Bending.lean) are

$$
 F+(L+T)m+I_{\max}+r_s+\Delta\le R,\qquad
 L+T+I_{\max}+m(F+r_s)+\Delta\le Q.
$$

Put $e=U+I_{\max}+r_s+\Delta$ and $e'=U+I_{\max}+mr_s+\Delta$. For some $l>0$ require $e+l\le d_0\le R-e-l$ and $e'+l\le c_0\le Q-e'-l$.

A continuation from $(\sigma R,z_0)$ follows $(\sigma P(v),Y(v))$, $v\ge1$, with $P(1)=R$, $Y(1)=z_0$ and differentiable components satisfying $|vP'-P|\le\delta$, $|vY'+Y|\le\eta$. The first physical contact is on $x=\sigma D_c$ for $1< v\le V_c$, at a height in $[-B_c,B_c]$. For the [clearance test](../lean/Fusion/Geometry/Arrival.lean) define

```math
\begin{aligned}
 M&=(R+\delta)V_c+Q,& e_c&=K^2 M^3,& H_c&=Q+e_c,\\
 P_c&=D D_c,& C_c&=F+2mT+(1+m)I_{\max},\\
 L_c&=P_c+C_c+(1+m)H_c,&
 E_c&=C_c+2mH_c+(1+m)K^2L_c^3/3 .
\end{aligned}
```

Require $KM\le1/2$, $E_c< P_c$ and

```math
\begin{aligned}
 R+mQ+C_c+(1-m)e_c&< P_c,\\
 P_c+C_c+mQ+(1-m)e_c&\le (R-\delta)V_c+\delta,\\
 mD_c+mF+T+I_{\max}+H_c&\le B_c .
\end{aligned}
```

The landing slab is the interval of radius $H_c$ centered at $m\sigma D_c-mA+Z-u$. Then $a_-=(P_c-E_c)/R$ and $a_+=(P_c+E_c)/R$ bound the registration slope on the landing slab. In particular, every landing is resolved if $(V_c-1)(\delta Q+(R+\delta)\eta)/R\le a_-h/2$. The ideal continuation $P(v)=Rv$, $Y(v)=z_0/v$ has zero registration discrepancy. [physical_arrival](../lean/Fusion/Geometry/FirstReturn.lean) gives first contact and [peak_transfer](../lean/Fusion/Geometry/HotSpot.lean) gives existence for the measures used in the theorem.

## Formal statement and verification

The theorem is [Fusion.Geometry.critical_current](../lean/Fusion/Geometry/CurrentPolicy.lean) with proposition [CurrentTarget](../lean/Fusion/Geometry/Current.lean). The proof above summarizes the formal argument. [Verification instructions and the other formal results](results.md) are separate from the paper. The [physical discussion](physical_relevance.md) in §5 is outside the formal claim.
