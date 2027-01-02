# Coupled regular running

**Regular-reference estimates and a conditional coupled recurrence; not Lean-verified.** This note combines the actual centered classical, coherent fermion, and regular quantum calculations. Closure of the actual compact signed measure, local scalar shape estimates and running-parameter reference normalization is required before applying the recurrence to interacting physical QCD.

The subsequent [finite-horizon compact normalization](compact_normalization.md) proof draft assembles the weak-shell induction with [compact ownership](compact_ownership.md) and [source maturation](source_maturation.md). It requires line-by-line verification and does not establish a continuum theorem. The results and qualifications in this note remain at their stated scopes. The [independent-flavour running extension](fermion_regulator.md) separates scalar masses and relative velocities by flavour.

## Deterministic background versus quantum corrections

Let $x=g^{-2}$, $t=1/x$. Use the actual positive classical family $x E_j(c)$ in [Regular classical refinement](classical_refinement.md), with calibrated clock $c$. The gauge scalar order-one quantum remainder has a curvature pair of zero **affine moment** plus individually cubic terms. Zero affine moment $R(1)=0$ is distinct from zero flat Hessian: the pair need not vanish as a quadratic operator. Write its pair as
$$ \sum_{p,y} \langle F_p,R(y)(F_{p+y}-F_p)\rangle . $$
The exact free curl-difference Hölder row in a common coarse anchor is $M^{-2}\min(1,(|y|/M)^\gamma)$, $\gamma<1$. Apply the same deterministic linear gradient-annihilating filling to the difference. Root count $M^4$ and two curl factors $M^{-4}$ leave $M^{-\gamma}$ times logarithmic support costs; long paths spend fixed exponent reserve. Extract the output pair by its actual constant commuting affine test, and put the nonlinear remainders in the cubic class. Thus the triangular recurrence has contracting pair and cubic diagonal bounds, with bounded pair-to-cubic forcing; weight the two norms accordingly. Do not apply a zero-Hessian Bianchi rewrite to this zero-affine pair.

Use as deterministic fermion background $D_j^{\rm cl}(B)$ the exact Gaussian Schur on the nested classical lift with the centered deterministic polar fermion row in [Symmetric fermion blocking](fermion_symmetry.md), at fixed calibrated parameters. It is not just a path-covariantization of the free flat symbol, and the curvature bilinear forcing in it is of order $\rho$, independent of $g$. If $D_s$ interpolates between two regular bilinear references, the Schur envelope is
$$ \partial_s D_{\rm eff}(D_s)=\bar P_s(\partial_sD_s)P_s $$
with the actual high inverse and low lifts at that $s$. A flat-zero curvature-bilinear remainder has contraction $M^4 M^{-3}M^{-2}=M^{-1}$ times logarithmic short-hull costs; actual marked low rows and long support reserve are needed, as before. Reference forcing from its flat path-covariantization can be calibrated by the common local flat coefficient and the small curvature norm. A bounded $O(\rho)$ flat-zero deterministic background class is thus consistent with exact Schur nesting. Fermion quantum irrelevant remainder is separate and of order $t$ in the regular recurrence; the even generation estimate is in [Regular quantum shells](regular_quantum.md). Linear inherited fermionic interactions may produce relevant jets by contractions, in particular quartic terms can feed the scalar mass. Project those terms, not discard them.

These deterministic families can be treated on compact analytic parameter disks: rescale the initial temporal slab to a fixed unit interval, the scalar saddle inverse/rank estimates are uniform for the clock and velocity in a small neighborhood and for small *retained* tree mass. At total ratio $n$ use a tree mass of order $m/n$, with the exact noisy mass and slope identities giving the analytic inverse calibration. This is the appropriate parameter for the high inverse, not an assumption that the interacting critical microscopic mass is $O(n^{-1})$. Rebase at each shell by the exact reference-family difference, projecting its affine and flat jets. Only the fixed-parameter deterministic reference has exact determinant and Schur telescope; changing parameters creates accounted local terms.

## Direct one-loop coefficients

The massless continuum relative-velocity calculation is in physical gauge units. Write $v$ for fermion/gauge speed, $\Gamma_0=\gamma_0$, $\Gamma_i=v\gamma_i$. For a unit Euclidean momentum direction let $u=k_0^2/k^2$ and $D=v^2+(1-v^2)u$. The sphere averages are
$$
 \mathbb E D^{-1}=\frac2{v(v+1)},\quad
 \mathbb E uD^{-2}=\frac1{v(v+1)^2},\quad
 \mathbb E(1-u)D^{-2}=\frac{2v+1}{v^3(v+1)^2}.
$$
They follow by the elementary $u$ density proportional to $u^{-1/2}(1-u)^{1/2}$. The resulting temporal and normalized spatial self-energy slopes have difference
$$
 a_s-a_0=\frac{4(v-1)(4v^2+3v+1)}{3v(v+1)^2}.
$$
The Schur insertion has sign $+g^2\Gamma S\Gamma$ in the Euclidean inverse, so relative speed changes with the opposite sign of this difference, multiplied by $C_F/(8\pi^2)$ and the shell logarithm. The longitudinal gauge part produces the common slope by the Clifford identity/Ward contraction. In the matter polarization rescaling spatial momentum gives electric and magnetic screening coefficients proportional respectively to $v^{-1}$ and $v$, and the gauge speed moves towards $v$. With $T_F$ the fundamental index and $N_f$ the flavors, the relative linear drift at one is attractive:
$$
 \delta'= \left[1-\left(\frac{C_F}{3\pi^2}
       +\frac{T_F N_f}{6\pi^2}\right)g^2\log M\right]\delta+\cdots,\qquad
 \delta=v-1 .
$$
This continuum coefficient is not by itself the actual lattice marginal.

For the centered direct high regulator at total ratio $n$, put $q=np$ and use the actual one-offset smoothed quotient saddle. If $T=K+qq^\sharp$ is the diagonal positive block and $U=qh/\|h\|$, the augmented saddle for $T-UU^\sharp$ and retained constraint $L$ has Schur
$$
 \begin{pmatrix}0&-U^\sharp T^{-1}L^\sharp\\
 -LT^{-1}U&-LT^{-1}L^\sharp\end{pmatrix}
$$
since $U^\sharp T^{-1}U=1$. Away from the principal cone the finite Schur inverse is uniform; near it use the actual high saddle inverse and the symmetry of multiplier and gauge-functionals to avoid dividing by the principal singularity. For high aliases $a,b$ the covariance correction is bounded by $C\tilde m_a\tilde m_b/(Q_a^2 Q_b^2)$, where $\tilde m_a=\prod_i(1+|q_{ai}|)^{-1}$, and the mixed principal/high estimate uses one such factor. The corresponding noisy fermion high correction is bounded by $C\tilde m_a\tilde m_b/(Q_a Q_b)$, by the rank-noise Woodbury identity; the high principal block is bounded. The complex strip gives the derivative estimates. The bounds also hold on fixed small velocity parameter disks by relative symbol derivative bounds (do not estimate the whole rescaled perturbation by $O(n)$).

For the principal self-energy the two local vertices pair internal aliases. A diagonal correction of either propagator gives a summable extra power and offset factor; an offdiagonal term needs both corrections. The leading diagonal full alias sum converts to the momentum annulus integral, with $p=q/n$, normalization $n^4dp$, free gauge and differentiated fermion rows $n^{-2}$. Near zero the actual sampled symbol, coherent contact and vertex have calibrated continuum slopes; lattice errors $O(|p|^{-3})$ are integrable in four dimensions. Vertex external derivative costs $1/n$ against $\sum_{Q\le Cn}Q^{-3}=O(n)$, and nominal seagull slope costs $n^{-2}\sum Q^{-2}=O(1)$. Thus the principal difference from the continuum logarithm, also its velocity derivative, is bounded uniformly in total ratio.

The actual composite fermion source requires a further cancellation. Write the retained gauge differential $Q_t=Q-d C_{\rm comp}$ with $C_{\rm comp}$ the centered connector average. In the ordinary high gauge $QA=0$, the root frame of the actual retained field is $\exp(-C_{\rm comp}(A))$. The polar fermion mean first derivative on a constant spinor equals the very same averaged connector. Therefore the derivative of the **original retained source expressed in the ordinary frame**, $\exp(-C_{\rm comp})Q_f$, kills a constant spinor. At intermediate stages,
$$
 C_{{\rm comp},l+1}=C_l(B_l^o)+C_{{\rm comp},l}(\mathrm{root}),
 \quad B_l=B_l^o-dC_{{\rm comp},l}.
$$
Endpoint covariance calibrates the differentiated stage source by $\delta Q_l(B_l^o)-C_l(B_l^o)Q_l^0$, so no tree-gauge gradients are omitted. The Berezin transformation has constant determinant at the chosen smooth gauge-frame extension. Summing scales $s_l=n_l/n$ gives source alias row $C\log(2+Q)/(1+Q)$ from $\sum_l s_l/(1+s_lQ)$; external phase differentiation has the same bound.

For constrained Schur $K$, high inverse $C_H$ and low lifts $P,\bar P$, the exact first variations are
$$
 \delta K=\bar P\,\delta D\,P-K\delta Q P-\bar P\delta Q^\sharp K,\qquad
 \delta P=-C_H\delta D P+C_H\delta Q^\sharp K-P\delta Q P.
$$
Differentiation once more gives the ordinary $D''-2D'C_HD'$ terms, mixed source terms with $\bar P\delta Q^\sharp\bar P D'P$ and its right counterpart, the pure $2\bar P\delta Q^\sharp K\delta Q P$ term, and terms with an exterior $K$. At massless zero momentum the pure source term has no derivative by the constant-source cancellation. Mixed terms have an extra offset/low-leg factor $\tilde m/Q$ and the source $\log Q/Q$, against the high covariance $Q^{-2}$; the alias sums converge including the rank corrections. Exterior-$K$ constant residue is scalar by all-coordinate Pin reflection and global color covariance (subtract the scalar relevant mass before extracting slope). By the contact cone identity in [Symmetric fermion blocking](fermion_symmetry.md) the raw scalar mass jet has no mixed linear mass/kinetic term; subsequent free mass slope factor is common. Thus the additional source diagrams do not introduce an unbounded relative-slope discrepancy. The independent algebra and alias estimates are paper-level; sequential Wick integration and the direct composite expression agree at fixed compatible period and total ratio when all induced interactions and normalization factors are kept. Passing at fixed ratio to the cover gives the rooted coefficient before the uniform-ratio estimate. Symmetric cutoff tail corrections are accounted in the regular graph norm.

For the stiffness affine jet, the exact high Gaussian/coarea and matter determinant telescope along a fixed reference to the full mixed Wilson determinant minus the terminal low Schur. The one-loop logarithm and its finite remainder use the same compatible physical boundary and affine test. A compatible construction uses half-cell aligned complete odd blocks and the relative reflection subcomplex on a doubled periodic box: tangential/normal parity chosen for relative forms, with $d$, sharp, centered mean and projected inverse commuting with reflection. Reflected image kernel errors at a root decay in its distance from the boundary; polynomial path factors in differentiated affine jets cost fixed reserve. The layer fraction per scale is $O(a_j/L_{\rm box})$, summable since $\sum a_j\le C a_{\rm terminal}$. Actual equivalence of the relative boundary/coarea heat calculation to this subcomplex and uniform reference-family estimates are required; arbitrary finite boundaries are not covered. The first regular raw quantum coefficient is a finite ultraviolet endpoint with bounded finite-order signature/Dyson derivatives as in [Regular quantum shells](regular_quantum.md); its induced irrelevant profile must be propagated by the actual projected contraction, not dropped.

## Conditional regular recurrence

At fixed reference $(c,v)$ let $V_j^0(c,v)$ be the order-one gauge irrelevant profile and $u_j^0(c,v)$ the order-$g^2$ fermion profile including all linear inherited contractions and projected jets. With the above strictly contracting triangular graph classes and bounded analytic forcing these profiles and parameter derivatives are uniformly bounded. Relative to the **current** family put
$$ A_j=V_j-V_j^0(c_j,v_j),\qquad B_j=U_j^f-t_j u_j^0(c_j,v_j),\quad t_j=x_j^{-1} . $$
Using the even-loop remainder $O(t^{1+\eta})$, $1/2<\eta<1$, bounded marked Wick dependence and $O(t)$ parameter increments, the intended regular recurrences are
$$
 \|A_{j+1}\|\le\theta\|A_j\|+C(t_j+|m_j|+|\Delta c_j|+|\Delta v_j|),\\
 \|B_{j+1}\|\le\theta\|B_j\|+
 C t_j(\|A_j\|+|m_j|+|\Delta c_j|+|\Delta v_j|)+C|\Delta t_j|+C t_j^{1+\eta}.
$$
Initialize at the actual raw leading profiles. These imply $A=O(t),B=O(t^{1+\eta})$ under the stated marginal increments. Subtracting the profiles at current parameters is essential; substituting the fixed $v=1$ profile would omit the inherited linear velocity response.

Let $b=2b_0\log M>0$, $b_0=(11 C_A-4T_F N_f)/(48\pi^2)$, and $\ell_0$ the positive relative-velocity coefficient above. The resulting conditional regular system is
$$
\begin{aligned}
 x_{j+1}&=x_j-b-d^x_j(c_j)-e^x_j(c_j)\delta_j+O(\delta_j^2+t_j),\\
 \log(c_{j+1}/c_j)&=t_j(a^g_j(c_j)+a'_j(c_j)\delta_j)+O(t_j\delta_j^2+t_j^2),\\
 \delta_{j+1}&=\delta_j+t_j[d^v_j(c_j)+(-\ell_0+e^v_j(c_j))\delta_j]
                    +O(t_j\delta_j^2+t_j^{1+\eta}),\\
 m_{j+1}&=M m_j+t_j a_j^m(c_j,v_j)+O(m_j^2+t_j|m_j|+t_j^{1+\eta}).
\end{aligned}
$$
Here $d,e,a^g$ are reference primitive discrepancies (not universal per-shell constants), and $a^m$ the actual projected scalar source. Fixed-parameter interval sums of discrepant one-loop coefficients must be uniformly bounded, with per-shell analytic parameter control. The system uses the real mass and velocity channels allowed by exact symmetry, and the Ward identity; it does not reserve an unphysical velocity/chemical-potential tuning parameter.

There is a useful moving-clock version of Abel summation. A length-$N$ interval primitive bounded by $C$ on a real parameter interval and $CN$ on a fixed complex disk has derivative $O(\log(2+N))$ on an interior real interval. Indeed in a half-disk the harmonic measure of its arc is $O(|\Im z|)$ near the diameter center. The two-constants inequality and a Cauchy circle of radius $c/\log(2+N)$ give the derivative; higher/mixed derivatives incur powers of the logarithm. Partition scales into bands $w_j=X+b(J-j)\asymp W$. Summation by parts within one band with $t\asymp W^{-1}$, $\Delta c=O(W^{-1})$ and $\Delta t=O(W^{-2})$ costs $O(\log^k(W)/W)$, summable over bands. Thus fixed-real uniform primitive bounds and per-shell complex analyticity can suffice, without claiming a uniform derivative of the entire cumulative primitive.

With terminal $x_J=X$ large, scalar terminal mass $O(X^{-1})$, bare physical relative speed $1$ and calibrated clock fixed, the conditional system admits the forward velocity/clock and backward stiffness/mass bounds
$$
 |\delta_j|+|\log(c_j/c_0)|\le Cw_j^{-\eta},\quad |m_j|\le C/w_j,\quad
 x_j=w_j+O(1+\log^2(2+w_j)).
$$
The forward Green product has uniform damping from $\ell_0$ since the weighted primitive errors are summable; the source Green sums are $O(w_j^{-\eta})$. The scalar mass inverse free map contracts backwards with derivative near $1/M$; the bounded $t$ source gives the mass estimate. Stiffness is backward with the unweighted band Abel errors. For a simultaneous fixed-point construction use predicted exact local recurrence increments in Abel differences (at the fixed point these are the actual adjacent increments), not arbitrary off-solution sequence increments in the damping product. The weighted profile contractions and forward/backward Green sums have strong cross edges in one direction and small reverse edges for large $X$; finite component weights damp the acyclic strong edges. This argument requires the indicated local analytic Lipschitz bounds for the coefficient maps and predictable increments, not just pointwise big-O estimates. The common field-normalization product has bound $(w_0/X)^{C/b}$.

This is a conditional weak-coupling flow theorem. The determinant/primitive-to-local-projector equivalence, actual uniform marked regular reference/shape bounds and ultraviolet initialization, and all-scale compact signed-sector envelope must hold in the same scheme and parameter family. The actual physical-temperature partition function and 3+1-dimensional continuum spectral counting do not follow from a regular recurrence alone.
