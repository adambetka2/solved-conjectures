# Symmetric fermion blocking

**Analytical, not Lean-verified.** Exact identities for the actual Wilson coherent-state transfer, its first contact-corrected noisy block and subsequent centered blocks. The free inverse and symmetry statements do not assume an interacting mass gap. The interacting running-mass and compact signed sectors are separate.

## Actual coherent transfer and contact

In the lower temporal gauge frame of a slab, the one-body Wilson Hamiltonian is $h(U(s))$. Its coherent transfer is the time-ordered exponential $T=\mathcal T\exp(-\int h\,dt)$, with the scalar Wilson Fock factor kept. On the full time circle put $L_{j+1,j}=W_j^{-1}T_j$ with the antiperiodic seam, $C=I-L$. This is an exact fermionic coherent-state kernel at fixed gauge history; the retained Grassmann fields are not replaced with a Euclidean isotropic guess.

Choose $\beta=\gamma_0$, $\alpha_i=i\beta\gamma_i$ and a charge-conjugation spin matrix $C_E$ satisfying $C_E\gamma_\nu^T C_E^{-1}=-\gamma_\nu$. For $B_C=C_E\beta^T$, coordinate transpose reverses the covariant sine and conjugates the Wilson Laplacian, giving $B_C h(U)^T B_C^{-1}=-h(U^*)$. Transposing the actual time-ordered transfer reverses order; combined with the time shift it sends $L^T$ to $L(U^*)^{-1}$. The determinant of $L$ is gauge-independent and equal to one in the stated spin/seam conventions (traceless one-body spin matrix and unitary temporal transports; an even spin multiplicity cancels the seam sign). Thus the determinant identity extends at singular $C$ by its polynomial form, and for invertible $C$,
$$
 B_C C(U)^{-T}B_C^{-1}=I-C(U^*)^{-1}.
$$
The centered covariance $C^{-1}-I/2$ is the part odd under this operation. The contact matters: conventional scalar noise applied directly to uncentered coherent fields is not a proof of charge conjugation after blocking.

For the first four-dimensional block let $\mathcal Q=M^{3/2}$ times the normalized spatial-temporal covariant mean, so $\mathcal Q\mathcal Q^\sharp=M^{-1}I$ in the unweighted fine-to-coarse contraction convention used for covariance. Equivalently use unit-normalized block row $Q$ and the explicit rescaling of the fine action. The normalized Grassmann noise identity uses the first covariance
$$ N_1=\alpha\beta-\frac{1}{2M}I
$$
in coherent variables, for fixed $\alpha$ large enough; it is nonsingular and the normalized insertion integrates to one for every fine pair. The resulting covariance is
$$
 G'_1=\alpha\beta+\mathcal Q(C^{-1}-I/2)\mathcal Q^\sharp .
$$
After the constant barred-field $\beta$ transformation this is the standard Dirac charge-conjugation identity, with $\alpha I$ scalar noise. Subsequent noisy blocks use that scalar noise and the same centered covariant row. The identities hold for generating polynomials even when $C$ is singular: prove them in the invertible domain and use the exact finite polynomial Gaussian identity to extend, or equivalently apply the symmetry change directly to the Berezin integral (swap Jacobian one). Integration over any gauge domain and selector law equivariant for charge conjugation preserves the identities, also for the regular connected polynomial. No sign or determinant inverse of the actual rough quadratic is inferred.

## Deterministic polar coisometry and reflections

For the row from a fine site to its centered block root, average all shortest internal transports $A_r$. On the regular small-curvature band they differ from a common path by $O(M^2\delta)$; choose the cap small at fixed $M$. Set
$$ T_r=A_r(A_r^\sharp A_r)^{-1/2} .$$
The inverse square root is analytic in the complex sharp continuation near that band. This is exactly unitary on the compact slice. $U(N)$ suffices for a fermion blocking row (it is not a new gauge link variable); an $SU(N)$ determinant normalization near the regular band is optional. The polar map is endpoint-equivariant, conjugation-equivariant and respects the ensemble of shortest paths under reflection, orientation reversal and permutation. Each site belongs to a disjoint block, so the normalized row is exactly coisometric; products of scaled rows have $\mathcal Q_n\mathcal Q_n^\sharp=n^{-1}I$. For rough singular path averages one can select a single unitary path by a normalized, symmetry-equivariant label with an invariant threshold. This preserves the noisified identity for every label; it remains a compact hard-sector operation. Importantly, the regular polar mean is deterministic: averaging different unitary-path Gaussian actions would produce nonquadratic background terms already at zero gauge fluctuation.

Time reflection is a statement about the directed transfer, not about a guessed even kinetic symbol. Let $J=\beta\gamma_5$, which conjugates $h$ to $-h$ and $\beta$ to $-\beta$. Reflect slab $j\to j+1$ to $-j-1\to-j$, with $W_{\rm ref}=W_j^{-1}$ and $U_{\rm ref}(s)$ the reversed path in the old upper frame (transform by $W_j^{-1}$). Time-order reversal gives
$$
 L_{\rm ref,\ edge}=\overline{\mathcal T}\exp(-\int h(U)\,dt)\,W_j,\qquad
 L_{\rm ref,\ edge}^{-1}=W_j^{-1}\mathcal T\exp(+\int h(U)\,dt).
$$
This is exactly $J L_{\rm edge}J^{-1}$ with reflected coordinate direction. Antiperiodicity is preserved by $j\mapsto-j$ on the lifted time circle. Since $F(L)=(I-L)^{-1}-I/2$ satisfies $F(L^{-1})=-F(L)$, the additional minus from $\beta$ gives the standard linear Pin time-reflection identity for $G_D=F(L)\beta$. Hence the first contact rule and later scalar noises preserve it with the reflected centered paths; the combined covariance is the invariant object, not the first contact noise alone. The regular domains must use the same symmetries, e.g. symmetric independent-noise cutoffs and covariant root chart labels.

For arbitrary raw history, $\gamma_5 h\gamma_5=-\beta h\beta$ and order reversal imply $\gamma_5 L\gamma_5=\beta(L^\dagger)^{-1}\beta$, hence $\gamma_5 G_D\gamma_5=G_D^\dagger$. These identities constrain real coefficients, not determinant positivity on rough fields. Together, charge conjugation and all individual coordinate reflections leave only a scalar relevant mass and the single vector kinetic derivative $\gamma_\nu$ in direction $\nu$; in particular $\beta$ at zero momentum and $\beta\gamma_i$ spatial kinetic tensors are excluded in the actual symmetric regular program. Spatial permutations equate the spatial slopes. The remaining two real slopes need physical clock/velocity control, not an independent chemical-potential tuning.

## Accretive free anchor and noisy elimination

At flat fields put
$$
 h(p)=\sum_i\alpha_i\sin p_i+\beta W(p),\quad W=r\sum_i(1-\cos p_i),\quad
 h^2=E^2I,\quad E^2\le C_r W .
$$
For small fixed slab aspect $c$, $C(\theta,p)=I-e^{-i\theta}e^{-ch(p)}$ is the actual sampled symbol. Its coherent negative-energy branch prevents direct accretivity. Take $P_\pm=(I\pm\beta)/2$, $R=P_+-e^{i\theta}P_-$. The exact covariant local row shift (inverse $P_+-e^{-i\theta}P_-$) has gauge-independent determinant. Then
$$
 RC=(1-\cos\theta)I+i\beta\sin\theta+
 \beta(I-e^{-ch})+(e^{-i\theta}-1)P_+(I-e^{-ch}).
$$
Taylor and Young give
$$ \Re(RC)\ge[\tfrac12(1-\cos\theta)+\tfrac c2 W]I $$
for small fixed $c$, since $\beta h=W+i\gamma_i\sin p_i$ and the cross term is at most $C cE|e^{-i\theta}-1|$. There is one zero and the linear slope is $i\beta\theta+c i\gamma_i p_i$; near zero the Dirac singular bound and compactness away from it give $\sigma_{\min}(RC)\ge c_c |p,\theta|$ with folded momenta. This is a fixed analytic periodic free symbol, not a purported globally positive interacting fermion determinant.

For the actual charge-symmetric contact reference, $C^{-1}\beta$ differs from $(RC)^{-1}$ by a bounded regularized term since the shift factor difference has a zero at the principal cone. The additional $\beta/2$ contact is bounded too. In normalized scale $n$, direct noisy covariance is
$$
 G_n(\theta)=\alpha_n I+n^{-1}\sum_a |m_a|^2 (C(p_a)^{-1}-I/2)\beta,\qquad
 \alpha_n=\alpha\frac{1-M^{-j}}{1-M^{-1}},\quad n=M^j.
$$
This expression uses the actual centered one-offset mean. The sole free pole is principal; away from it choose $\alpha$ sufficiently large. Rank noise gives uniform accretivity of the inverse reference at nonzero momenta and the correct principal slope. In the high inverse, interpolate the bounded contact/row correction from $RC$ using the noisy Woodbury Schur denominator; the perturbation from the bounded $C^{-1}$ correction is $O(n^{-1})$, while at the principal alias the rank penalty lifts the cone. The ordinary accretive anchor with penalty has homotopy to identity: nonprincipal scaled blocks have singular lower bound of order $1+Q_a$, the principal Schur has a fixed positive noise gap, and the same estimates on a fixed complex strip give exponential rows. This works also for the direct composite ratio; small signed retained tree mass is allowed by high-gap perturbation. An anchored complex log is enough; positivity of the full determinant is not a premise.

The canonical low injection has high aliases bounded by $C|m_a|/(1+Q_a)$. Grouping the max folded alias as in [Regular classical refinement](classical_refinement.md) gives absolute rows, physical fine leg $M^{-3/2}$, and the differentiated short-hull row (the one-offset logarithmic factor is harmless at fixed large $M$). This is the scale-4 field normalization. A field-dependent reference requires the actual regular covariant chart perturbation, not merely pointwise free invertibility.

At the first coherent contact the exact scalar zero-mode parameter is $d=2\tanh(cm_{\rm phys}/2)$; the contact-centered inverse cone is $2\beta\tanh[(i\theta+c h)/2]$. It has zero mixed first mass/kinetic jet at the massless point. Then the noisy scalar mass and kinetic relations at each step are
$$
 m'=\frac{M m}{1+\alpha M m},\qquad
 Z'_\nu=\frac{Z_\nu}{(1+\alpha M m)^2}.
$$
After normalizing temporal field slope, use the corresponding normalized mass map with relevant derivative $M$. The vertex Ward identity follows from exact gauge covariance:
$$
 \sum_\nu(1-e^{ik_\nu})\Gamma_\nu(p+k,p)=K(p)-K(p+k).
$$
These are free/reference identities and symmetry constraints. They do not prove the actual interacting critical scalar counterterm or the physical continuum limit.
