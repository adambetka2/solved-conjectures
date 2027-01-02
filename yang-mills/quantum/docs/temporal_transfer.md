# Anisotropic Wilson temporal transfer

**Analytical results independently reviewed on paper; not Lean-verified.** Actual finite-volume compact Wilson gauge theory and number-conserving bounded quadratic Wilson matter, including nondegenerate flavors. The comparison is to the actual Hamiltonian thermal trace, with sufficiently fine temporal regulator at each spatial mesh. It does not provide an isotropic or spatial continuum renormalization theorem.

## Symmetric sampling without determinant positivity

Write $K=-\kappa\Delta$, $V=V_g+F$, $V_g=J W\ge0$, with $\kappa=c_e g^2$, $J=c_m g^{-2}$ and $F=d\Gamma(f(U))$ plus bounded local scalar. The one-body $f$ has bounded operator norm and each axis derivative $D_i f$ bounded trace norm, uniformly in volume. For $n\tau=T$ define positive compact $P_\tau=e^{-\tau V/2}e^{-\tau K}e^{-\tau V/2}$ and $Z_d=\operatorname{Tr}_{\rm phys}P_\tau^n$. All gauge projections commute.

For positive $A,B$ with $B$ bounded invertible, $B^{1/2}AB^{1/2}$ is similar to $AB$ and its norm squared at most $\|BA^2B\|$. Apply to all antisymmetric exterior powers: the logarithms of eigenvalues of $(B^{1/2}AB^{1/2})^2$ are weakly majorized by those of $BA^2B$. Convex increasing exponential on finite prefixes and then monotone limit compare trace powers. With $A=e^{-\tau K/2}$, $B=e^{-\tau V/2}$ this gives dyadic monotonicity of sampled traces; strong Trotter convergence and trace Fatou imply $Z_c=\operatorname{Tr}_{\rm phys}e^{-TH}\le Z_d$.

For the upper set $\sigma=t-\tau/2$, $M=e^{-\sigma V}$. The evolution $v(t)=M(t)e^{-tK}M(0)^{-1}v(0)$ reaches $P_\tau v(0)$ and is governed by $G=V+MKM^{-1}$. On invariant axes
$$
M D_iM^{-1}=D_i+A_i,\qquad
A_i=\sigma D_i V_g+\int_0^\sigma e^{-sF}(D_iF)e^{sF}\,ds .
$$
Decompose $A_i=S_i+J_i$ into Hermitian and skew-Hermitian parts. On full domain (and then forms)
$$
\operatorname{Re}\langle v,Gv\rangle=\langle v,Vv\rangle+\kappa\sum_i\|(D_i+J_i)v\|^2-\kappa\sum_i\|S_i v\|^2 .
$$
The mixed anticommutator is skew. The exact one-body conjugation of $d\Gamma(D_i f)$ and $\|d\Gamma(B)\|\le\|B\|_1$ give matter Hermitian part $O(\tau)$ and skew part $O(\tau^2)$ per axis, without exponential Fock-volume factors. The magnetic gradient satisfies $\kappa\sum_i|D_iV_g|^2\le C V_g$. Young with parameter $\tau^2$ therefore gives
$$
\operatorname{Re}G\ge(1-C\tau^2)H-C\tau^2 V_{\rm sites}.
$$
Apply the energy derivative on each antisymmetric $k$-fold exterior power: the real-part bound on its generator is the sum of the first $k$ eigenvalues of the right-hand side. On dense smooth wedge tensors integrate, then extend by density. Exterior norms and the finite-prefix log-majorization argument give $Z_d\le e^{CT\tau^2 V_{\rm sites}}Z_c((1-C\tau^2)T)$. With uniform extensive ground upper/lower bounds and free electric plus Fock trace upper bounds, convexity gives $|\langle H\rangle_u|\le C V_{\rm sites}[1+(1+\log_+(1/(g^2T)))/T]$ on the relevant thermal interval. Hence
$$
0\le\log Z_d-\log Z_c
\le C V_{\rm sites}\tau^2[T+1+\log_+(1/(g^2T))].
$$
Pure is the same proof with $F=0$. No signed path measure is used.

## Temporal Wilson fermion stencil

Let spatial Wilson Dirac part $K_s$ obey $h=\beta K_s=h^*$, with $\beta=\gamma_0$. In the two spin sectors write blocks $K_{++},K_{+-},K_{-+},K_{--}$; $K_{-+}=-K_{+-}^*$. Put $A=I+\tau K_{++}$, $B=I+\tau K_{--}$, $C=\tau K_{+-}$, $D=-C^*$. The standard temporal Wilson residuals in temporal gauge are
$$
r_n^+=A_n u_n+C_n v_n-u_{n-1},\qquad
r_n^-=B_n v_n+D_n u_n-v_{n+1}.
$$
Replace the first row by $A^{-1}r^+$ and the second by $-r^-+DA^{-1}r^+$. With $X_n=(u_{n-1},v_n)$ this is exactly $X_{n+1}-T_n X_n$, where
$$
T_n=\begin{pmatrix}I&0\\-C_n^*&I\end{pmatrix}
\begin{pmatrix}A_n^{-1}&0\\0&B_n\end{pmatrix}
\begin{pmatrix}I&-C_n\\0&I\end{pmatrix}>0.
$$
For small $\tau$, $A,B$ positive uniformly. The AP seam $X_{n+N_t}=-R^{-1}X_n$ yields recurrence determinant $\det(I+R T_{N_t}\cdots T_1)$ times fixed row/permutation sign; $\det R=1$ on both spin sectors for SU(N) color. At $K_s=0,R=I$ both determinants are $2^q$ for one-body dimension $q$, fixing the sign. Thus actual Wilson-time determinant equals $\prod_n\det A_n$ times this chronological determinant. Exterior Fock identity represents the latter as $\operatorname{Tr}_{\rm Fock}\Gamma(R)\prod_n\Gamma(T_n)$, without pointwise determinant positivity.

The local transfer generator $h_\tau=-\tau^{-1}\log T$ is Hermitian and $h_\tau=h+O(\tau)$ in uniform one-body operator norm and weighted exponential Schur norm: expand $A^{-1}$ and log in the weighted algebra of bounded local $K_s$; a local axis derivative uses a rooted trace-norm insertion with same estimates. The scalar correction $c_\tau=-\tau^{-1}\log\det A+\operatorname{Tr} K_{++}$ is $O(\tau V_{\rm sites})$; its convergent closed-path log series has gauge-invariant rooted norm $O(\tau)$ and bounded local derivative. For the actual Wilson stencil with spatial periods at least two $\operatorname{Tr}K_{++}$ is gauge independent, so its contribution is deterministic. The modified Fock generator $d\Gamma(h_\tau)+c_\tau$ differs from actual by $O(\tau V_{\rm sites})$ in operator norm. Exact seam ordering agrees with gauge-projected sampled heat transfer by cyclic trace and $\Gamma(R)$ insertion. Thus the normalized Wilson-time determinant with HEAT gauge kernels equals sampled trace of this modified Hermitian Hamiltonian and differs in log partition from actual by $CV_{\rm sites}\tau^2[T+1+\log_+(1/(g^2T))]+CT\tau V_{\rm sites}$. No sign assumption.

## Temporal gauge Wilson kernel

Calibrate normalized central convolution $Q_\sigma$ by density proportional to $e^{-v(U)/\sigma}$ with $\sigma=\kappa\tau$, $v(\exp X)=|X|^2/4+O(|X|^4)$. Wilson fundamental real trace character tensor expansion gives strictly positive Fourier eigenvalues $\lambda_R\le1$. In fixed irrep $R$ with Casimir $C_R$, local Haar Laplace expansion gives
$$
|1-\lambda_R-\sigma C_R|\le C\sigma^2(C_R+C_R^2)\quad(\sigma C_R\le\delta).
$$
Indeed covariance of exponential coordinates is $2\sigma I+O(\sigma^2)$, fourth moments $O(\sigma^2)$, and the character cosine remainder is bounded by $|X|^4C_R^2$. Global $q_\sigma\ge c h_{c'\sigma}$ by compact Gaussian kernel upper, hence $\lambda_R\le e^{-c\min(\sigma C_R,1)}$. Integration by parts with Casimir and $\|\Delta^k q_\sigma\|_1\le C_k\sigma^{-k}$ gives polynomial high tails; the bound on derivatives uses Gaussian scaling at identity and exponential tail elsewhere. Weyl counting then yields for real $n\ge n_0+1$ and $k n_0>D/2$
$$
\operatorname{Tr}_{\rm link} Q_\sigma^n
\le C(1+(\sigma n)^{-D/2})+C\sigma^{-D/2}e^{-c(n-n_0)}.
$$

Put $Q=\bigotimes Q_\sigma$, $K_1=(I-Q)/\tau$, $K=\kappa\sum C_e$. All reduce physical space. Product eigenvalues give $K_1\ge c\min(K,\tau^{-1})$ and on kinetic cutoff $K\le L$ with $\tau L\le\delta$, $\|K_1-K\|\le C\tau(L^2+\kappa L)$. Let $W_0=\|V\|$ and $R\ge1+W_0$. For $L$ much larger than $R+W_0$, the complement kinetic is at least $cL$ for both $K,K_1$. Off-diagonal Young with parameter $cL/2$ bounds each low ordered eigenvalue of $K+V,K_1+V$ between the corresponding finite compression eigenvalue and that value minus $CW_0^2/L$. This applies to every low index by minmax and the complement threshold.

For positive Wilson sampled transfer $P_W=e^{-\tau V/2}Qe^{-\tau V/2}$ the Rayleigh quotient of $(I-P_W)/\tau$, after $y=e^{-\tau V/2}\psi$, is
$$
\frac{\langle y,[K_1+(e^{\tau V}-I)/\tau]y\rangle}{\langle y,e^{\tau V}y\rangle}.
$$
The coordinate map is invertible. Numerator perturbation is $O(\tau W_0^2)$, denominator $1+O(\tau W_0)$; affine bounds using lower energy $-W_0$ cover negative eigenvalues. Taking $-\tau^{-1}\log$ of transfer eigenvalues yields paired low-energy error
$$
\delta_*=C[W_0^2/L+\tau(L^2+\kappa L+(R+W_0)^2)]
$$
whenever either paired energy is below $R$ with a padded threshold. Thermal tails above $R$ are bounded by $e^{-TR/2+TW_0/2}$ times free heat trace or free $Q^{n/2}$ trace. For the latter use positive eigenvalues of $Q^{1/2}e^{-\tau V}Q^{1/2}$ (same as $P_W$ by $A^*A,AA^*$) and minmax. Uniform extensive ground upper and low eigenvalue matching bound normalized tails. Choose $R$ from desired error and free trace bound, then $L$ and sufficiently small integer-compatible $\tau$ so $T\delta_*$ and normalized tails vanish. This gives vanishing normalized absolute log partition error and doubled trace-ratio error. For usual AF $g^{-1}$ polylogarithmic, $V_{\rm sites}=O(a^{-3})$, $T=O(a^{-1})$, a deliberately nonoptimal schedule is $\tau=O(a^{15+\eta})$, $\eta>0$. Deterministic temporal Haar and Fock normalization constants cancel in the doubled ratio with identical $\tau$.

Together these are a genuine sign-safe comparison between fully time-discrete anisotropic conventional Wilson gauge and fermion regulator and actual continuous-time Hamiltonian. Spatial continuum renormalization, isotropic time step and optimal algorithmic cost are separate.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
