# Electric energy on one SU(N) link

Fix $N\ge2$ and a link $e$ in a finite product of SU($N$) with Haar probability. Write $t(U)=\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}(U)/N$. The $k$ plaquettes through $e$ have traces $t(s_pu)$, where $u$ is the selected link and each staple $s_p$ is an oriented product of three other links.

Let $M(f)=\int|f|^2$, and let $K_e(f)$ be the sum of the integrated squared derivatives along a Frobenius orthonormal basis of $\mathfrak{su}(N)$ on $e$. For continuous real or complex waves with continuous derivatives along each axis, put
```math
E(f)=\kappa\sum_\ell K_\ell(f)+J\int\sum_p(1-t(U_p))|f|^2,
\qquad E_0=\inf_{M(f)>0}\frac{E(f)}{M(f)}.
```

**Theorem.** For $\kappa,J\ge0$ the first bound below holds. For $\kappa>0$ and $J\ge0$ the second also holds, with $C_N$ depending only on $N$.
```math
\begin{aligned}
\kappa K_e(f)&\le E(f)-E_0M(f)+JkM(f),\\
\kappa K_e(f)&\le E(f)-E_0M(f)+C_N\sqrt{\kappa(\kappa+Jk)}\,M(f).
\end{aligned}
```
([`strong_form_relative`](../../lean/MassGap/QuantumRigidity/SUNHamiltonianForm.lean#L408), [`weak_form_relative_uniform`](../../lean/MassGap/QuantumRigidity/SUNWeakForm.lean#L238))

## Proof

**1. Delete the incident terms.** Let $E_R$ be the variational bottom after deleting the selected derivative and the $k$ incident plaquettes. Slicing at fixed $u$ gives $E(f)\ge\kappa K_e(f)+E_RM(f)$. Extend a trial wave on the remaining links constantly in $u$. Each incident trace has Haar mean zero, so $E_0\le E_R+Jk$.

**2. Freeze the link.** Now keep the incident plaquettes. Take the infimum $E_F$ over frozen values $u=a$ and waves on the remaining links. Again $E(f)\ge\kappa K_e(f)+E_FM(f)$. To compare $E_0$ with $E_F$, multiply a frozen trial wave by a normalized translate of
```math
p_R(U)=\max\{0,1-\|U-I\|_F^2/R^2\}^2.
```

**3. Electric cost.** A finite cover of the ambient unit ball by balls of radius $1/4$ rescales to a cover at radius $R/4$. Choosing a group element in each occupied ball covers the group cap by translates of the cap of radius $R/2$. Thus the ratio of their Haar masses is bounded by a constant depending only on $N$. On the smaller cap $p_R^2\ge1/4$. Each axis derivative is bounded by $4/R$ and vanishes outside the larger cap. Hence $K_e(p_R)/M(p_R)\le C'_N/R^2$.
([`matrixCap_doubling`](../../lean/MassGap/QuantumRigidity/SUNCap.lean#L48), [`capK_over_mass_bound`](../../lean/MassGap/QuantumRigidity/SUNPacket.lean#L251))

**4. Magnetic cost.** Pair $U$ and $U^{-1}$ in the packet average. For every staple $s$,
```math
t(sU)+t(sU^{-1})-2t(s)
=-\frac1N\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\big(s(U-I)(U-I)^*\big).
```
The absolute value is at most $`\|U-I\|_F^2/N`$. Translation to $a$ therefore costs at most $JR^2/(2N)$ per plaquette. Taking infima gives
```math
E_0-E_F\le\frac{\kappa C'_N}{R^2}+\frac{JkR^2}{2N}.
```
Set $R^2=\sqrt{\kappa/(\kappa+Jk)}$. The real and imaginary parts contribute additively to mass and energy. Embedding the real waves into the complex domain gives equality of the two variational bottoms. (`shiftedPacket_trace_bound`, `complexBottom_eq_real`)

## Round SU(2) normalization

With the three unit quaternion rotations, the [degree-$`p`$ packet](../electric-packets/PROOF.md) gives
```math
E_0-E_F\le \kappa\frac{3p^2}{4p+1}+Jk\frac{3}{2p+3}.
```
Taking $p=1+\lceil\sqrt{2Jk/\kappa}\rceil$ bounds this cost by $\tfrac32\kappa(1+\sqrt{2Jk/\kappa})$. ([`weak_form_relative_sqrt`](../../lean/MassGap/QuantumRigidity/SU2HamiltonianForm.lean#L685))

## Limits

These bounds control one link at a time. Their use for states near the variational minimum is given in [plaquette variance](../plaquette-variance/PROOF.md). They leave the energy of collective excitations open.
