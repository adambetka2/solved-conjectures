# Wilson contact positivity

**Paper-level analytical results, not Lean-verified.** The following statements concern the normalized first contact split of the actual coherent Wilson transfer at zero chemical potential, at fixed spatial lattice cutoff. They strengthen the algebraic identities in [Symmetric fermion blocking](fermion_symmetry.md). Neither positivity of the original low determinant, the signed physical-temperature pressure, nor continuum QCD is asserted.

## Positive full contact

Write $\beta=\gamma_0$, $J=\beta\gamma_5$, with standard four-spin Wilson fermions. The instantaneous one-body Hamiltonian $h(t)$ is Hermitian and $Jh(t)J^{-1}=-h(t)$, including the scalar Wilson term and real mass. If $T$ is the actual time-ordered slab transfer, multiplication in its original order gives
$$
JTJ^{-1}=(T^*)^{-1}.
$$
The spin-independent unitary antiperiodic shift $S$ commutes with $J$, so $L=ST$ satisfies $JLJ^{-1}=(L^*)^{-1}$. The determinant of $L$ is one: the instantaneous spin trace vanishes by anticommutation, and the temporal permutation and seam signs cancel in the full spin multiplicity. These are pointwise identities for arbitrary compact time-dependent gauge histories.

Let $C=I-L$, $N=\alpha I-\beta/2$ with $\alpha>1/2$. Insert the normalized on-site Grassmann contact with Dirac covariance $N$. Its coherent high matrix is
$$
H_C=C+\beta N^{-1}=B-L,
\qquad
B=(\alpha I+\beta/2)(\alpha I-\beta/2)^{-1}
=B_+P_++B_-P_- ,
$$
where $P_\pm=(I\pm\beta)/2$, $B_-=B_+^{-1}=\eta$. Take $\alpha$ sufficiently close to $1/2$ from above so $\eta$ is small, and a sufficiently small fixed slab duration $c$. The global barred row change $R=\eta P_+-S^*P_-$ gives
$$
\widehat H=RH_C
=I-\eta P_+ ST-\eta S^*P_-+P_-(T-I).
$$
The finite-range bounded Wilson generator gives $\|T-I\|\le e^{Cc}-1$ uniformly in arbitrary compact histories, so $\|\widehat H-I\|<1/2$. The same estimate holds in a fixed weighted path norm for sufficiently small exponential weight. The determinant of $R$ is positive, since the negative-spin multiplicity is even and the spinless temporal permutation with its seam signs has determinant of modulus one and real sign.

Now $JBJ^{-1}=B^{-1}$ and $\det B=1$. Taking determinants,
$$
\det H_C
=\det(B^{-1}-(L^*)^{-1})
=\det(B-L^*)=\overline{\det H_C},
$$
using even dimension and $\det L=\det B=1$. The deformation $h(t)\mapsto sh(t)$, $0\le s\le1$, retains the uniform high inverse and the real determinant. At $s=0$, the shifted matrix is block diagonal with $I-\eta S$ and $I-\eta S^*$ in equal spin multiplicities; its determinant is strictly positive by conjugate pairing. Hence $\det H_C>0$ for every actual compact history in this contact regime. The normalized Grassmann contact prefactor $\det N$ is positive.

For comparison with the existing $\gamma_5$ identity, set
$$
G=(C^{-1}-I/2)\beta.
$$
Since $f(Z^{-1})=-f(Z)$ for $f(Z)=(I-Z)^{-1}-I/2$, the ordered transfer symmetry implies $\gamma_5G\gamma_5=G^*$. At singular $C$ use the exact finite Schur matrix
$$
D'_0=M^{-1}C,\qquad M=CN+\beta=H_CN,
$$
rather than the singular covariance. For nonsingular $C$, $(D'_0)^{-1}=\alpha I+G$. Perturb $L$ by $e^{i\theta}L$; the inverse-adjoint relation survives and generic small $\theta$ avoids eigenvalue one. The contact high inverse persists by continuity. Passing back to $\theta=0$ proves $\gamma_5D'_0\gamma_5=(D'_0)^*$ on the singular set as well.

Subsequent ordinary scalar-noise blocks with spin-independent covariant interpolation $Q$ and the adjoint barred interpolation preserve this symmetry by the covariance or Schur identity. The antilinear order-reversing involution on Grassmann generators that interchanges barred and unbarred variables through $\gamma_5$ fixes $\bar\psi A\psi$ when $\gamma_5 A\gamma_5=A^*$. It also fixes the normalized scalar-noise contact. Matched full-spin Berezin integration and real bosonic high-mode integration preserve this reality. In an ordinary convergent connected-log regime the normalized real scalar factor is strictly positive by continuation of the interaction strength from zero. The statement concerns the ordinary full-spin reference; marked principal cuts and the actual low signed determinant require separate treatment.

## Positive comparator for a cut shape

Let $P$ retain arbitrary time-site slots, with all spin and color entries at each slot. Use the globally shifted high matrix before cutting. Write $b_t$ for the number of retained sources whose temporal shift target is deleted, and $b_s$ for the total spatial hopping boundary over slabs. Complete the partial temporal permutation $PSP$ on the retained indices to a unitary $\widetilde S$ by closing each retained run of a spatial column into a cycle, with identity color on each added arrow. There are exactly $b_t$ missing sources and $b_t$ missing targets. On each slab replace the spatial generator by its restricted Dirichlet generator, deleting crossings but retaining the original diagonal Wilson and internal entries. Its exact ordered transfer is $T_D$.

The full contact on the retained space with $\widetilde S T_D$ obeys the preceding inverse-adjoint symmetry, determinant-one identity and uniform high inverse. Its determinant is strictly positive by the same deformation proof. In particular its shifted near-identity log has zero imaginary part: at zero generator the power-series traces are conjugate pairs and the continuous log cannot acquire a nonzero multiple of $2\pi i$ during the deformation.

For the comparison, set $T_P=PTP|_P$. In a Dyson expansion about the generator with all crossings deleted, a term returning to $P$ requires an even number of off-diagonal crossings, at least two. The crossing generator is bounded in operator norm and has trace norm at most a constant times the number of boundary slots. Thus the trace-ideal Dyson estimate per slab, summed over slabs, gives
$$
\|T_P-T_D\|_1\le Cc^2 b_s.
$$
On the shift, $\|PSP-\widetilde S\|_1\le Cb_t$. The actual positive-spin shift term also contains $PS(I-P)TP$; its rank is bounded by the number of incoming cut arrows times the fixed spin/color dimension. This term and all shift differences are multiplied by $\eta$. Hence
$$
\|\widehat H_{PP}-\widehat H_D\|_1\le C(\eta b_t+c^2b_s).
$$
Both matrices and their straight interpolation lie within operator distance $1/2$ of the identity. Integrating the inverse times the matrix difference yields the exact anchored-log estimate
$$
\left|\log\det\widehat H_{PP}-\log\det\widehat H_D\right|
\le C(\eta b_t+c^2 b_s).
$$
This bounds the magnitude and phase of the actual cut determinant relative to a positive comparator without adding dimensions. It does not assert that the actual cut is positive.

For a complete-column mask $b_t=0$, and the comparison is localized on actual spatial cross-and-return paths. For arbitrary time masks, the completion arrows have zero spatial displacement if entire time columns are internal fibres in a static spatial graph. The geometric log series then retains spatial exponential weights and actual boundary tags; temporal labels sharing a column must be treated jointly. The artificial arrows are not local in a four-dimensional spacetime metric, and the estimate supplies no independent factorization of distant temporal labels.

## Negative bare-mass accretivity defect

Let the dimensionless real Wilson mass be $m=-u$, $u>0$, so $W(t)=W_0(t)-u I$ with $W_0$ the nonnegative covariant spatial Wilson Laplacian. Write $T_{\rm phys}=nc$ for the dimensionless original-time inverse temperature, and let the spatial side lengths be $R_i$. The retained contact kernel satisfies the cutoff-uniform trace bound
$$
\boxed{\operatorname{Tr}(\Re D'_0)_-
\le C T_{\rm phys}u\prod_{i=1}^3(1+R_i\sqrt u).}
$$
In a cubic box with $R\sqrt u\ge1$ this is $C T_{\rm phys}V u^{5/2}$. The subscript minus is the positive negative part of a Hermitian matrix.

Indeed $h\beta+\beta h=2W$. For a slice factor $E=e^{-sh}$,
$$
\beta-E\beta E^*=2\int_0^s e^{-th}W e^{-th}\,dt .
$$
Telescope this identity through each actual ordered slab, then conjugate by $S$. Since a slab has bounded duration, $Q_0=\beta-L\beta L^*\ge -R_0$ for some $R_0\ge0$ with
$$
\operatorname{Tr} R_0\le C\int_0^{T_{\rm phys}}\operatorname{Tr} W(t)_-\,dt.
$$
There is no amplification over the whole number of thermal slices.

For each compact gauge field, the trace of the covariant Wilson-Laplacian heat kernel is bounded by the free scalar heat trace times the spin/color multiplicity. Expand in closed nearest-neighbor paths; each color trace is bounded in absolute value by the color dimension and the corresponding scalar path weights are nonnegative. Since $(u-\lambda)_+\le u e^{(u-\lambda)/u}$ and the periodic one-dimensional free heat sum at time $1/u$ is at most $C(1+R_i\sqrt u)$ by its elementary Fourier series,
$$
\operatorname{Tr} W(t)_-\le C u\prod_i(1+R_i\sqrt u).
$$
Finally, direct multiplication using $M=CN+\beta$ gives the exact nonsingular-contact identity
$$
D'_0+(D'_0)^*=2\alpha D'_0(D'_0)^*+M^{-1}Q_0(M^*)^{-1}.
$$
It is valid even when $C$ is singular and $M^{-1}$ is uniformly bounded by the high contact estimate. Taking the trace of the negative part gives the stated result, since $A\ge -P$ with $P\ge0$ implies $\operatorname{Tr} A_-\le\operatorname{Tr}P$.

The correction $K=(\Re D'_0)_-$ commutes with $\gamma_5$ and makes $D'_0+K$ accretive. It is not asserted local. If an actual corrected regulator has singular gap $\delta$, the determinant identity bounds the absolute multiplicative cost of removing $K$ by $\exp(\delta^{-1}\operatorname{Tr}K)$. This supplies no signed lower bound. Near-zero eigenvalues can change the sign even when the negative-part trace is small. Actual critical mass tuning, low signed determinant and continuum pressure remain open.

## Adjustable spatially localized mass correction

The negative-part correction can be replaced by an explicit covariant heat correction. For $1\le\ell\le u^{-1/2}$ put $P_\ell(t)=u e^{u\ell^2}e^{-\ell^2W_0(U(t))}\ge W(t)_-$. It has operator norm $O(u)$ and trace at most $Cu\prod_i(1+R_i/\ell)$. In the absolute spatial weighted row and column norm at exponent $c/\ell$ it also has norm $O(u)$: dominate every color path by the scalar symmetric continuous-time walk, and bound $\mathbb E e^{(c/\ell)|Z|_1}$ by the sum of the eight signed coordinate exponential moments of the lifted walk, each bounded by $\exp[C\ell^2(c/\ell)^2]$. This is independent of compact gauge history and periodic wrapping.

Use $P_\ell$ instead of $W_-$ in the ordered slab congruence above to obtain an explicit positive $R_\ell$ with $Q_0\ge-R_\ell$, weighted norm $O(u)$, and trace bounded by $C T_{\rm phys}u\prod_i(1+R_i/\ell)$. Actual slab propagation is spatially local over its fixed duration. Define $K_0=M^{-1}R_\ell(M^*)^{-1}/2$ and $K_\ell=(K_0+\gamma_5K_0\gamma_5)/2$. The global contact inverse has a fixed weighted path bound, so $K_\ell$ has the same spatial-range bound and trace order. Since $\Re D'_0$ commutes with $\gamma_5$, both summands dominate $-\Re D'_0$. Thus $D'_0+K_\ell$ is accretive and $\gamma_5$-Hermitian. This is an auxiliary positive reference correction to be subtracted as an exact source, not a physical mass change.

On large boxes the trace density relative to thermal volume $V/T_{\rm phys}^3$ is $O(uT_{\rm phys}^4/\ell^3)$. Taking $\ell=T_{\rm phys}/\sigma_f$ with $u\ell^2\le1$ gives $O(uT_{\rm phys}\sigma_f^3)$ while matching the selected fermionic spatial length. Any determinant bound using a singular gap must verify that gap for the corrected operator; trace positivity alone is insufficient.

At one ordinary noisy block with scalar covariance $\alpha I$, set $A=D+K_\ell$, $H_A=A+Q^*\alpha^{-1}Q$. If the actual regular high inverse is bounded and $\|H_A^{-1}K_\ell\|<1$, the ordinary high determinant log difference is exactly $\log\det(I-H_A^{-1}K_\ell)$, bounded in absolute value by $\|H_A^{-1}K_\ell\|_1/(1-\|H_A^{-1}K_\ell\|)$. Its coarse Schur difference is exactly
$$
D_{\rm new}(D)-D_{\rm new}(A)=-\alpha^{-2}QH_D^{-1}K_\ell H_A^{-1}Q^*.
$$
The positive reference Schur kernel is accretive by the quadratic form of the eliminated noisy system, and the difference has the corresponding trace cost. This is a fixed-step identity, not an all-scale relevant-mass contraction. If the original hard high inverse is unavailable, the difference must remain an exact source in the normalized insertion. None of these corrections establishes a signed low determinant lower bound.

The same correction can give an actual arbitrary-history form gap, not just trace repair. Use $4P_\ell$ in the ordered congruence, so $W_0-u+4P_\ell\ge c_1(W_0+uI)$ by splitting its spectral variable at $2u$. Uniform Wilson hopping gives $\|h(t)v\|^2\le C(\langle v,W_0(t)v\rangle+u^2\|v\|^2)$. For $g=M^{-*}f$, put $b_j=(S^*g)_j$ and $\chi_j(s)=T(c,s)^*b_j$ on slab $j$. Its derivative is $h(s)\chi_j(s)$ and its norm is comparable to $\|b_j\|$ over the bounded slab. Define
$$
I_j=\int_0^c\langle\chi_j(s),(W_0(s)+u)\chi_j(s)\rangle\,ds.
$$
The corrected contact identity controls $\|C^*g\|^2+\sum_j I_j$. Cauchy in time gives $\|\chi_j(s)-b_j\|^2\le Cc I_j$. Therefore, with $\overline W_j=c^{-1}\int_0^cW_0(s)ds$, one has $c\langle b_j,\overline W_j b_j\rangle\le C I_j$ and $c u\|b_j\|^2\le C I_j$. Also $(C^*g)_j=g_j-\chi_j(0)$, so $\|(I-S^*)g\|^2\le2\|C^*g\|^2+Cc\sum I_j$.

Set the genuine averaged spacetime covariant form
$$
\langle g,\mathcal L g\rangle=\|(I-S^*)g\|^2+c\sum_j\langle b_j,\overline W_jb_j\rangle+cu\|g\|^2.
$$
For the positive contact correction $K_\ell^0$ using $4P_\ell$ we obtain $\Re(D'_0+K_\ell^0)\ge c_2 M^{-1}\mathcal L(M^*)^{-1}$. Symmetrizing with $\gamma_5$ leaves at least half the bound because both corrected forms are positive. Since $\mathcal L\ge cuI$ and $M$ is uniformly bounded, the corrected real $\gamma_5$-Hermitian reference has singular gap at least a constant times $u$ for $u>0$ (all constants at fixed contact and slab aspect). It is invertible with positive determinant. At $u=0$ the derivative form still holds without this gap. The correction retains the preceding trace and spatial locality bounds up to constants. Removing it in the true signed physical trace is not justified by this positive-reference form inequality.

## Relative determinant cost from temporal coercivity

For the corrected reference just constructed, write $D=D'_0$, $D_+=D+K_\ell$, with the factor four in the heat correction understood. Let $n$ denote the number of slabs. The following absolute determinant estimate retains the temporal form rather than using only the gap:
$$
\left\|K_\ell^{1/2}D_+^{-1}K_\ell^{1/2}\right\|_1
\le C(1+n\sqrt u)\prod_i(1+R_i/\ell).
$$
Indeed, let $A=\Re D_+>0$. Factoring $D_+=A^{1/2}(I+iH)A^{1/2}$ with $H$ Hermitian gives an inverse contraction for the middle factor, and the Schatten Cauchy–Schwarz inequality bounds the left side by $\operatorname{Tr}(K_\ell A^{-1})$. As $A$ commutes with $\gamma_5$, the trace equals $\operatorname{Tr}(K_\ell^0 A^{-1})$. The coercivity inequality and cyclicity bound this by $C\operatorname{Tr}(R_\ell\mathcal L^{-1})$, with constants including the factor four.

The spatial term of $\mathcal L$ is nonnegative, so its inverse is bounded by the inverse of $(I-S)(I-S^*)+cu I$. The slab insertion $R_\ell$ is block diagonal in time, even though its spatial blocks need not be diagonal. The diagonal temporal inverse, acting separately in each spatial column, is bounded by the untwisted scalar cycle value
$$
\frac1n\sum_{k=0}^{n-1}\frac{1}{4\sin^2(\pi k/n)+cu}
\le C\big((nu)^{-1}+u^{-1/2}\big).
$$
To see the domination, expand the temporal heat kernel in closed walks and take norms of the unitary transport products before integrating in heat time. The scalar bound follows by separating the zero mode and comparing the remaining terms using $\sin(\pi k/n)\ge 2\min(k,n-k)/n$. Thus the estimate is uniform even under holonomy cancellation of the temporal spin seam. Multiplication by $\operatorname{Tr} R_\ell\le Cnu\prod_i(1+R_i/\ell)$ proves the claimed trace-norm bound, with fixed slab aspect.

The determinant identity gives
$$
\frac{|\det D|}{\det D_+}
\le \exp\left[C(1+n\sqrt u)\prod_i(1+R_i/\ell)\right].
$$
It requires no inverse of $D$. For a nonsingular $D$, the real determinant sign is the parity of the real eigenvalues of $K_\ell^{1/2}D_+^{-1}K_\ell^{1/2}$ greater than one, with algebraic multiplicity, since this relative matrix is $\gamma_5$-Hermitian. Their number is bounded by its trace norm. This does not exclude eigenvalue one, control distance from one, or establish a signed lower bound after integration of the physical gauge fields.
