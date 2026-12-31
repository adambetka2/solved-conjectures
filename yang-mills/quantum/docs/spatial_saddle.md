# Spatial Fourier saddle

**Source-dependent analytical progress toward the unchecked physical-scale candidate.** The actual real scalar source saddle, including existence, bijectivity, coercivity and uniform $H^2$ inverse, has been checked in Lean during development with standard axioms only. Native integration and independent statement verification of the full physical claim are separate. The compatible-grid complex operator continuation and group-general shell estimates are developed at paper level in [Physical shell](physical_shell.md); no native Lean verification of them is claimed. This note is a precise intermediate step for [Physical gauge-field capacity](physical_capacity.md), not a newly established continuum result.

Use the actual equal-mesh alias symbols of [Tong's spatial discretization](https://hexagonmath.org/2612.06184v1): discrete gradient $q$, box symbol $u_i$, $m=\prod_i|u_i|^2$, link average $L_i A=\sum m u_i A_i$, scalar average $M\phi=\sum m\phi$, $P=I-M^*(MM^*)^{-1}M$, and positive slab curl symbol $K$. The source saddle is
$$
S(A,\lambda)=((K+qPq^*)A+L^*\lambda,LA).
$$
Write $\|A\|_{H^j}^2=\sum_\ell(1+|q_\ell|^2)^j|A_\ell|^2$ on the actual real alias fiber. The slab energy ${\cal E}(A)=\sum w_{\rm face}|\operatorname{curl}A|^2+\|P\operatorname{div}A\|^2$ has verified coercivity on $\ker L$: ${\cal E}(V)\ge\kappa\|V\|_{H^1}^2$, $\kappa=(c/6)10^{-18}$, independent of alias count and real coarse frequency. The explicit principal-alias lift $RB=B_j/(m_0u_{0j})$, other aliases zero, obeys $LR=I,\ \|RB\|_{H^1}^2\le K_R\|B\|^2$, $K_R=49\cdot128^2$. The full form upper is ${\cal E}(A)\le c^{-1}\sum |q|^2|A|^2$.

For a solution $S(A,\lambda)=(f,B)$ put $V=A-RB$. The exact saddle stationarity and Cauchy–Schwarz on the weighted curl/projected-divergence feature give
$$
{\cal E}(V)^2\le2{\cal E}(V)(\kappa^{-1}\|f\|^2+{\cal E}(RB)).
$$
Dividing in the nonzero case and using the lift yields
$$
\|A\|_{H^1}^2\le4\kappa^{-2}\|f\|^2+
K_R(2+4/(\kappa c))\|B\|^2 .
$$
Testing stationarity by $R\lambda$ similarly gives $\|\lambda\|^2\le2K_R(\|f\|^2+c^{-2}\sum |q|^2|A|^2)$. In particular zero forcing and data imply zero solution; finite equal dimensions give actual bijectivity, not an assumed inverse.

The exact telescope $q_i u_i=D_i$, $|D_i|\le2$, $m\le|u_i|^2$, $\sum m=1$ gives the sharper real column bound $\sum m^2|q|^2\le12$, and $\sum m^2\ge1/4096$ by the principal alias estimate. Write $z=(MM^*)^{-1}Mq^* A$; the actual equation rearranges
$$
(K+qq^*)A=f-L^*\lambda+qM^*z .
$$
The column bounds give a squared norm upper of $3\|f\|^2+3\|\lambda\|^2+36\cdot4096^2\sum |q|^2|A|^2$. On the high aliases the explicit per-alias elliptic inverse for $K+qq^*$, with the low-alias weight bounded directly by four, yields
$$
\|A\|_{H^2}^2\le4\|A\|^2+
3(108/c)^2(3\|f\|^2+3\|\lambda\|^2+36\cdot4096^2\sum |q|^2|A|^2).
$$
Combining these estimates gives a uniform actual real inverse bound from $\ell^2\times$coarse to $H^2\times$coarse. This removes a real analytic obstacle to the exponential row estimate.

## Remaining continuation

The factorial-series slab coefficient has the correct real restriction, holomorphy and a uniformly nonzero denominator in a small complex strip; these facts and the general analytic inverse perturbation estimate have been checked. To finish the source row argument, the entire continued saddle must be shown uniformly bounded $H^2(\theta_{\rm real})\times\mathrm{coarse}\to\ell^2\times\mathrm{coarse}$, including the alias-dependent rank corrections and analytic Gram lower. A proposed proof replaces conjugates by opposite-frequency sharps, bounds the weighted diagonal by $C(1+|q|)^2$, and uses summable box weights for the rank corrections. Schwarz estimates then preserve inverse bounds in a fixed strip and periodic alias reconstruction permits shifting a Fourier contour. That last full operator/contour assembly is not yet a checked result.

Separately, deterministic centered tent coarse maps and reflection-positive removal of rough histories extend to arbitrary fixed $SU(N)$ in two spatial dimensions conditional on the regular shell comparisons. The shrinking coupling in that dimension permits the multiscale chessboard probability recurrence; logarithmic running in three spatial dimensions does not permit the same uniform discard. Actual nonlinear shell comparison, aspect-ratio control in that comparison and the full physical state-count lower/upper are not established by the scalar result. In $3+1$ dimensions an inherited large-field operation and the matter critical flow are also necessary. No mass gap or continuum QCD claim follows.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
