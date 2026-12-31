# Compact ownership

This note gives the compact-sector part of the finite weak-horizon construction. It concerns a fixed compact gauge group $SU(N)$, a fixed finite set of fundamental Wilson flavours, the original Hamiltonian transfer, and compatible lattices on which the local blocking charts of [classical refinement](classical_refinement.md) are defined. The ordinary fixed-domain quantum reference is that of [regular quantum](regular_quantum.md); the fermionic conventions are those of [fermion symmetry](fermion_symmetry.md).

The construction is a paper-level proof draft. Its purpose is to control repeated compact and moderate sectors without an assumed mass gap, arbitrary rough-field inverse, or positive signed fermionic conditional measure. It is not a continuum limit theorem, a terminal thermal-pressure estimate, or a formally verified proof. All comparisons below take place on a finite weak horizon; constants may be chosen after the fixed blocking pitch, gauge group, field content, and geometry, but must be independent of that horizon and of the compatible lattice volume.

## 1. Positive constituents and the exact source representation

Write the actual canonical classical action at shell $j$ as
$$
 A_j(B;c)=\sum_\alpha p_{j\alpha}(B;c),\qquad
 p_{j\alpha}=\|W_{j\alpha}\|^2.
$$
The index $\alpha$ includes the constituent identity of each positive row. When several rows are attached to a coarse root, their grouping is a Hilbert direct sum, not a sum of amplitudes before squaring. In particular, row identities and fractional coefficients survive the ordinary deterministic stationary lift.

At a fixed value of the reference parameter $c$, the ordinary constrained refinement is the same at every use of a given shell:
$$
 A_{j+1}(B';c)=\min_{Q_jB=B'} A_j(B;c).
$$
Here and below the minimum means the ordinary strictly convex local stationary branch on the specified regular chart, not an unrestricted minimum over arbitrary rough compact fields. The original, centred one-offset polar map $Q_j$ is retained on ordinary configurations. Changes of its active coordinate do not change this map.

A signed source occurrence records its actual connected coefficient support $X$, replaced physical guard slots $J$, genuinely held compact slots $D$, positive constituent fractions $N$ omitted from the canonical reference, latent positive dominating measure $\mu$, nonnegative finite-local old energy $E$ in its birth units, and signed coefficient $F$. A coefficient may depend on explicit real raw variables and on analytic external coefficients and Grassmann legs. A positive row is not omitted merely because a real coefficient depends on it. Old latent cardinality is not the number of current physical coordinates. Correlated sources are retained jointly.

For a compatible occurrence family the exact partition integrand has the form
$$
 \begin{split}
 \int dB_{\mathrm{out}}\,d\chi\,\prod_\Gamma d\mu_\Gamma\,
 &\exp\left[-\lambda_j A_j(B)
       +\lambda_j \sum_\alpha n_\alpha p_{j\alpha}(B)
       -\sum_\Gamma E_\Gamma\right]\\
 &\times \exp\left[\lambda_j\sum_{i\,\mathrm{active}} U_i(B)\right]
 W_j(B,\chi)\prod_\Gamma F_\Gamma
 \prod_{p\notin \cup J_\Gamma}\chi_p(B).
 \end{split}
$$
Here $0\leq n_\alpha\leq1$ is the total omitted fraction, $U_i$ is a live deterministic single-pair moderate correction defined in section 4, $W_j$ is the ordinary even Grassmann and scalar reference, and $\chi_p$ denotes a physical guard factor. The partition is the sum over compatible families. Values in $D$ are supplied by their latent measure, not integrated a second time against ordinary Haar measure. Overlapping positive ownership is assigned once. There is no division by a signed determinant or by a guard that can vanish.

An omitted constituent belongs to a genuine original hard ancestry. It need not have a nonzero current hard descendant. An original hard birth possesses a positive rarity budget; the projected representatives of two births can merge, but do not split or mint new budgets from ordinary analytic or moderate factors. The unused reserves of merged representatives are retained together. When an ancestry dies, its current omitted fractions are restored once, and its remaining signed coefficient may continue as an ordinary real source without physical ownership.

### Temporal initialization

At the first temporal sampling retain all sampled spatial endpoints and temporal vertex transports. In the lower-slice temporal frame a slab path transforms under the constant endpoint transformations at that slice. The upper endpoint is aligned by the retained temporal transports. Thus the original heat bridge, its return root, the magnetic plaquette, the coherent fermion transfer and invariant hard-path tests are jointly covariant. The Berezin transformation uses the actual endpoint colour rotations and preserves the antiperiodic seam convention.

There are two distinct origins of compact occurrences.

* A hard endpoint or endpoint plaquette label omits specified canonical near constituent rows. The actual compact endpoint and its heat/bridge variables are latent, and the finite short rows of the actual selected deterministic nominal path are retained as nonnegative birth-unit energy. A full-minus-short row difference is an exact signed factor.
* A hard return-path label at regular sampled endpoints carries its actual stochastic heat-bridge measure. It does not by itself omit a sampled canonical row or give a deterministic kinetic row for a Brownian path.

The ordinary selected-root temporal reference and its normalized coherent scalar are those of the cited temporal/quantum construction. The original physical return-path cutoff and the ordinary analytic broad high cutoff need not coincide. Their difference is an exact marked real tail, not an alteration of the reference on only one side of a normalized comparison. Any artificial positive penalty used to define a compact extension has no physical birth charge; its omitted constituent identity is recorded separately.

## 2. Current ownership, rather than a historical support bound

A positive row at the current shell is written in the actual original raw chart. Only the finite actual dependencies of old positive latent rows, genuine compact held slots, and actual local stencils necessary to hold them can require freezing positive-row variables. A regular integration buffer, a bounded real coefficient, or a long analytic graph is not a physical compact mask.

At a selected nominal configuration $x=0$, a crossing row is split by the exact identity
$$
 p_\alpha(x)=p_\alpha(0)+[p_\alpha(x)-p_\alpha(0)].
$$
The bracket retains its first, second, and higher derivatives in the outer integral. Owning the nominal constant does not justify deleting those derivatives. Fully frozen finite short rows have zero outer derivative because all their actual raw arguments are held; crossing rows do not.

For ownership calculations truncate an actual row graph before squaring:
$$
 p_\alpha^L=\|W_\alpha^L\|^2,\qquad
 p_\alpha-p_\alpha^L
$$
is kept as an exact signed factor. In particular the finite near energy is nonnegative, whereas a truncation of the square itself would not imply that property. Every newly omitted short canonical constituent is assigned to one eligible causal old hard representative or genuine fresh hard birth. If more than one representative is eligible, use the normalized symmetric choice. The canonical fraction is still omitted only once.

Let $t_j$ be the maximum current short physical support radius about projected hard representatives. Actual local stencils, projection of connected supports and fixed short truncations give
$$
 t_{j+1}\leq C_d t_j/M+C_{M,L}.
$$
This estimate concerns current raw positive dependencies, including the actual finite dependency of the selected nominal constant. It does not contain the volume of a long analytic hull or the number of past microscopic variables. When current raw variables are frozen they enter the latent integral; their earlier constituents do not become new current dependencies. With fixed $t$ satisfying the displayed inequality, the current physical near support contains at most $C_t r_j$ slots, where $r_j$ is the number of active projected hard representatives.

A true compact output face is handled by retaining its original active raw crossing in the latent coordinates and integrating its selected output against a normalized kernel. An unaffected face uses the literal original exclusive Haar active inverse. A proposed change of active crossing uses another crossing of the same face; the other faces do not use that crossing. For a dependent raw coordinate that must be held, choose an alternate active outside the held set if available, or designate the face as an affected output of the existing hard ancestry. There is no extra active Jacobian for an affected original raw crossing.

The kernel choice is a partition identity. In particular, selecting a currently regular output face on behalf of an existing hard ancestry does not demand a new physical rarity proof. Its actual dependency support, missing nominal rows and scalar cost are assigned to that old representative.

## 3. Selected scalar normalization and the outer reserve

Use the original prospective unaffected coarse outputs and old-only punctured centre before evaluating fresh physical labels. After selection the outer Taylor centre changes according to the same actual rooted stationary programme. The original relative-coordinate labels are translated, not reselected. Short changed derivation stencils carry actual physical or shape witnesses; long changes remain actual tagged graph coefficients. Local reflected comparison is used only on a full regular box.

For a genuinely fresh unowned witness, choose an actual positive fractional charge
$$
 D_S^L=\sum_{\alpha\in\mathrm{near}(S)}
                 \theta_\alpha\|W_\alpha^L\|^2,
 \qquad \sum_{\mathrm{labels}}\theta_\alpha\leq b.
$$
At the same unaffected original coarse value, the local unowned row recovery gives $D_S^L\geq\kappa |S|$ on its actual label, with the short/full difference smaller than a fixed fraction of this bound. The exact action split retains all unselected positive shares. The fresh charge is not a probability conditional on an arbitrary exterior holonomy. A moderate witness near an old owned support is not counted by spending the old row again.

The nonstationary linear outer force is handled by a separate relative energy. On an outer annulus beyond all frozen short stencils use
$$
 E_t^L(x)=\sum_{\alpha\in A_t}
 \|W_\alpha^L(x)-W_\alpha^L(x^P)\|^2,
$$
where $x^P$ is the actual selected nominal centre, including the current paired reference when present. The constant and first derivative of $E_t^L$ vanish at the free nominal value. The annular choice is an exact real partition of unity. Its damping is
$$
 I_t e^{-\lambda A}
   =\bigl(I_t e^{-\lambda\eta E_t^L}\bigr)
       e^{-\lambda(A-\eta E_t^L)}.
$$
Choose $\eta$ small relative to the actual derivative gap. The row-observation and shell inequalities bound the weighted square of the remaining linear force by $C B_t+\epsilon h$, where $B_t$ is the actual boundary-band relative energy and $h$ the size of the selected physical support. Young's inequality in the normalized Gaussian graph integral then costs
$$
 \exp(C\lambda B_t+\epsilon\lambda h)
          \exp\left(\sum_e r_e z_e^2\right),
$$
with small diagonal coefficients and trace $O(h)$. The original annular damping pays the first factor pointwise on the selected shell. The damping is a real insertion and is not differentiated. No retained baseline curvature or old positive latent energy is subtracted to pay this force.

For $d_O$ genuine free high bosonic coordinates, the actual scalar high factor, before normalized high expectation, is
$$
 (2\pi)^{d_O/2}g^{d_O}\det(A_O)^{-1/2}
       J_{\mathrm{shape}} K_{\mathrm{other}},
 \qquad g=\lambda^{-1/2}.
$$
The ordinary fixed-domain reference has the corresponding factor with $d_0$ free coordinates. Thus the missing Gaussian factor is $g^{d_O-d_0}$, with exactly the original Haar and active coarea factors. This contributes at most $C(d_0-d_O)\log(\lambda+2)$ to the logarithmic envelope. An affected original active raw coordinate is not an ordinary free Gaussian variable and must not be counted twice. The tree gauge is normalized Haar.

The actual outer matrix is the chosen regular-reference shape matrix with physical constraints and the indicated small relative perturbation. Frozen independent short dependencies remove only their own derivatives; the other principal high directions retain the gap. A direct strong ordinary covariance graph extended to the compact real domain is made a positive auxiliary covariance by adding diagonal support on actual bad local windows. On a good reflecting window its short covariance agrees with the corresponding ordinary regular covariance, and long tails and the IMS localization error are small. The added diagonal terms are tagged at the actual bad windows. The ordinary untagged covariance programme is unchanged. This auxiliary construction is not an assertion that the compact reference on a rough field is the physical Gibbs measure.

For fermions, keep the exact normalized contact or ordinary Dirac noise insertion. The high pivot is the actual chosen-reference high matrix; its determinant and low Schur term occur once. At a local compact core one may pad complete actual high/noise blocks by normalized identity covariance on their raw Grassmann pairs, treating the true core and crossing bilinears as explicit marked polynomial factors. Complete blocks ensure that zero extension of the outer variables removes exactly the dropped block-mean rows, not partial constraints. The outer high gap follows from the actual regular good-window accretive/first-anchor estimates and localization: every outer window is separated from the truly unknown gauge core, the local short matrix agrees with the ordinary good-window matrix, and the long/commutator errors are small. Exterior inverse and determinant are expanded in the same actual path/resolvent programme; the identity-core difference is marked. There is no inverse of a rough signed low determinant.

The normalized boson/fermion graph estimates differentiate the covariance density and actual Grassmann covariance, not bounded real insertions. Overlapping ordinary monomial and true-tail-tested scalar slots are counted once. Unused source-only high variables are integrated with their exact normalized conditional Gaussian marginal. Their entropy can consequently be made arbitrarily small per actual support variable; it is not an independent-density constant per enclosing box.

With original latent values fixed, schematically the selected connected envelope is bounded by
$$
 \left(\prod w_{\mathrm{old}}\right)
 \exp[-\kappa\lambda n+\epsilon\lambda h
             +C |F_H|\log(\lambda+2)]
$$
times the actual graph reserves and distinct physical Gaussian tail factors. Here $n$ counts genuine new unowned witnesses and $F_H$ is the actual finite physical support of held positive dependencies, not all real or analytic source dependencies. The constants for finite local geometric kernels are included once. The statement normalizes against the same ordinary fixed-$x$ scalar and even Grassmann reference; it does not normalize separately on each physical label.

## 4. Finite-age moderate pairs and absorption into old hard ancestry

A regular moderate physical label is not a hard birth. Its actual positive unowned charge at birth $i$ is $D_i=\sum_\alpha\theta_{i\alpha}p_{i\alpha}$, with numerical selected fractions $\theta_{i\alpha}\leq b$. It defines a single deterministic softened scalar reduction $U_i$ under the ordinary stationary programme. In current action units,
$$
 U_i^{l+1}=\frac{\lambda_l}{\lambda_{l+1}}
 R_{l,c_l}(U_i^l),\qquad
 R_{l,c}(U)=A_{l+1}(c)-\min_{Q_lB=B'}(A_l(c)-U).
$$
The ordinary common rebase is performed in both references. The individual pair has finite age $k_p$. If several pairs coexist, the exact difference
$$
 R_{l,c}\left(\sum_i U_i\right)-\sum_iR_{l,c}(U_i)
$$
is retained as a marked signed source. Its charge-parameter expansion consists of terms containing at least two distinct charge labels. The actual regular analytic stationary programme therefore bounds its marked coefficient norm by $C_{k_p}b^2$ per participating local root, rather than $O(b)$. Its finite-age $\lambda$-cost is paid by the original moderate reserve, choosing $b$ after the age and threshold constants. The deterministic pair reference remains an additive sum of singles.

The scalar pair graph can use the fixed strong ordinary spatial exponent and ordinary field radius. In the actual sparse stationary construction, the projected local base hull obeys $D_0+\rho_M L$, with the fixed $M$ chosen so that the stronger output exponent consumes only a fraction of the incoming reserve. Independent raw high marks and seam-relative continuation are the same as for the ordinary scalar. A pair vertex has degree at least two at flat, rather than the degree-three ordinary irrelevant remainder. The estimate on a short old hull consequently uses the second power of the fine curvature bound. There is no need to prove irrelevant contraction for a pair: a fixed norm growth $C_M$ per age is permitted, and $b$ is chosen small enough that the perturbed Picard construction remains in the same graph algebra.

The envelope identity
$$
 R_{l,c}(U)=\int_0^1 U(x_{sU})\,ds
$$
also shows why labeled scalar coefficients retain their flat order. Each correction of the stationary point has at least one perturbative force, hence order at least one at flat. Differentiation of a degree-two input coefficient followed by insertion of the corresponding corrections preserves order at least two. This avoids assigning a flat-jet property only to a cancellation of unrelated charge labels.

### Stable row identities under moving parameters

At a fixed pair age, the single deterministic $U_i$ is an analytic function of the finite vector of actual clock parameters $c_l$ and ratios $\lambda_l/\lambda_{l+1}$ in the actual regular analytic family. The birth row coefficients are fixed numerical labels in this comparison. The graph norm of the labeled function is $O(C_{k_p}b)$, and Cauchy's estimate on the fixed compact parameter neighborhood gives the same order for each parameter derivative. The function vanishes at zero charge.

Freeze all the parameters in this finite vector to the current $c_j,\lambda_j$. With the actual weak running increments $O(1/w_j)$, the weighted action error is $O(C_{k_p}b/w_j)$. After multiplication by $\lambda_j\asymp w_j$ this is a finite entropy-size exact signed rebase, not an energy loss.

At common fixed $c_j$ the nested regular constrained minima compose on the original common interior stationary chart. If $x_0$ is the ordinary nested stationary backlift, then
$$
 D_i(x_0;c_j)=
 \sum_\alpha\theta_{i\alpha}
 \|W_{i\alpha}(x_0;c_j)\|^2
$$
is literally a subset of the current canonical direct-sum constituents, with the original numerical fractions. It is not a charge on independently re-evaluated unrelated rows.

In the actual fixed-age joint regular chart let $x_1$ be the softened stationary point and $d=x_1-x_0$. Ordinary strong convexity and the actual row derivative bound give
$$
 A(x_1)-A(x_0)\geq c_k\|d\|^2,
 \qquad
 \|\sqrt\theta(W(x_1)-W(x_0))\|\leq C_k\sqrt b\|d\|.
$$
Completing the square yields
$$
 \begin{split}
 U_i^{\mathrm{frozen}}
 &= A(x_0)-(A-D_i)(x_1)\\
 &\leq D_i(x_0)+2C_k\sqrt{bD_i(x_0)}\|d\|
             -(c_k-C_k^2b)\|d\|^2\\
 &\leq(1+C'_kb)D_i(x_0).
 \end{split}
$$
Consequently one can reserve a fixed expanded fraction $P_i=C_k D_i(x_0)$ of the actual birth constituent rows. All live reserved fractions together are small, by choosing $b$ after the finite age and root incidence constants. Reserve a share only if it is unowned. The reserve is a deterministic bookkeeping fraction, not a second rarity charge.

### Exact absorption without an early restoration cost

An existing hard ancestry can approach a still-live regular pair under projection. Removing the pair by an $O(b\lambda)$ strength-restoration bound on every such occasion would exhaust the old hard birth reserve. Instead predict the next baseline physical support from the current old representatives, their actual short owned and held stencils, saturation stencils specified below, and fixed map/guard/cleanup locality. This support has radius
$$
 t_{\rm base}\leq C_d t/M+C_{M,L}
$$
before new absorptions. Absorb a live pair whose projected actual short function support, reserved row footprint or short selected-response stencil meets this baseline, while its original current input is still on its regular guard. The reserve footprint projects within $t_{\rm base}+C L_p/M+C\leq t$, where $L_p$ is its short truncation radius. A pair born in such a collision uses its actual positive birth charge directly. A genuinely new true hard collision uses its own original hard birth and the corresponding first-contact estimate. A moderate-only far label gives no new hard token.

Use the actual full positive reserve $P_i$, truncated $P_i^L$ before squaring, and short reduction $U_i^L$. On the original regular support $U_i\leq P_i$ up to the exact small running and truncation correction. Set $V_i=\min(U_i^L,P_i^L)$. The following identity is exact:
$$
 \begin{split}
 e^{-\lambda(A-U_Y-U_i)}
 ={}&e^{-\lambda(A-U_Y-P_i)}\,
 e^{-\lambda(P_i^L-V_i)}\\
 &\times e^{\lambda[(U_i-V_i)-(P_i-P_i^L)]}.
 \end{split}
$$
The middle factor is a bounded real insertion, at most one. It is not differentiated and its whole argument set is not frozen. The last exponent is the actual long, clamp and running correction:
$$
 (U_i-U_i^L)+(U_i^L-V_i)-(P_i-P_i^L).
$$
The clamp term is bounded by the two short/full errors and the finite running error. The strong finite-age pair graph allows the energy part to be made smaller than a fixed fraction of the original $b\delta_m^2$ moderate rate by a short radius
$$
 L_p=O_M(\log(1/\delta_m)+\log C_{k_p}+k_p),
$$
with the actual finite parameter constants included. Far selected hard interactions with unabsorbed pairs may be $O(b)$, not $O(b^2)$; choose the short collision stencil also using the actual fixed one-shell weak shape exponent. The remaining tagged long interaction is bounded by $C_{k_p}b e^{-c\mu_{\rm sh} L_p}$ per actual root, small relative to the pair's original rate over its age. This does not require the weak exponent of an arbitrarily long composite window.

Removing the small full reserve from the positive derivative reference preserves the outer gap, with the actual marked force $O(b\delta)$ paid by a Young cost $O(\lambda b^2\delta^2)$. Other pairs remain additive singles. The original birth marker is retained exactly once. No expensive early restoration is performed.

For a current constituent $\alpha$, let $a_\alpha$ be its unowned fraction and $\vartheta_\alpha\leq a_\alpha$ the absorbed reserved fraction. The outer action retains
$$
 (a_\alpha-\vartheta_\alpha)p_\alpha(x)
$$
with all actual derivatives. At the output, the transported old missing fraction is $1-a_\alpha$, the newly absorbed missing canonical fraction is $\vartheta_\alpha$ (actual nominal energy zero, with the exact real bracket retained), and the remaining fraction $a_\alpha-\vartheta_\alpha$ has the actual nominal constant described in section 2 if it meets the baseline changed region. Otherwise its nominal reference is the same ordinary canonical constituent. In the former case the total omitted fraction is
$$
 (1-a_\alpha)+\vartheta_\alpha+(a_\alpha-\vartheta_\alpha)=1.
$$
In particular there is no comparison of $\vartheta_\alpha p_\alpha(Y_{\rm shape})$ with $\vartheta_\alpha p_\alpha(Y_{\rm can})$: that entire actual positive fraction was already removed. Every other reservation meeting a prospective full deletion is handled before this step.

Old absorbed fractional omissions can accumulate. Fix a small threshold relative to the high derivative gap. Before the NEXT shell, if an inherited omitted constituent fraction reaches half the threshold, include its actual finite dependency stencils in the baseline held support of that existing ancestry. Use another active crossing outside these stencils or hold the original affected crossing. The removed short row then has no outer derivative. Remaining unfrozen missing fractions, together with the small new reserve, stay below the threshold. This next-shell rule is essential: current absorption of a bounded real bracket does not enlarge the current physical frozen set and therefore does not cause a chain of same-shell absorptions.

The baseline support at the next shell includes all actual saturated dependency stencils and all possible physical reset cones of the projected old representatives. Thus checking the next baseline is sufficient; it is not necessary to predict a growing many-shell exclusion radius. A newly absorbed fractional scalar changes no physical output map. Outside the baseline an unexpected true-hard output of the original unaffected map is a new genuinely unowned witness; an ordinary moderate output remains in the regular pair chart. At the death of the old hard token restore its total current omitted canonical fractions once, independently of the number of absorbed historical pairs.

## 5. Deterministic two-window lifetime

A one-step sparse anchor estimate alone does not give a weighted lifetime for old hard sectors. In particular old-owned moderate curvature may continue to generate low-threshold comparison marks without a new positive charge. We use two successive windows of $k$ original blocks each, with $n=M^k$.

### Cleanup window

Classify low-threshold marks on the ORIGINAL fine field, with
$$
 \delta_{\rm clean}\ll \delta/(C_k n^2),
$$
where $C_k$ also covers the actual intermediate nonlinear path comparisons. The old physical near/held support $S$, enlarged for fixed recovery, has $|S|\leq C_t r$. Marks within $S$ are geometric only. Marks on unavailable active-pair supports cause failure of the relevant candidate tile, charged to that pair's finite existing age; other unowned marks use actual positive recovery once. Far moderate-only marks designate failed tiles and do not authorize a reset. Genuine future intermediate hard/physical witnesses and their actual causal cones are counted by their own original labels.

For each final block choose an interior anchor uniformly and connect its central root to it by a shortest monotone path. Connect adjacent anchors by fixed-order Manhattan paths. The selected face transport $P_e$ is the root-to-anchor path, anchor-to-anchor path, and inverse of the next root-to-anchor path. Reversing a face reverses the transport.

In a conceptual coarse plaquette the root paths cancel. Sorting its bounded number of signed coordinate segments interchanges perpendicular steps through $O(n^2)$ elementary fine plaquettes. In four dimensions a specified marked fine plaquette is hit with probability at most $C n^{-2}$: its two complementary coordinates must equal the corresponding independent uniform anchor coordinates (after the fixed segment order), with bounded multiplicity of lifted representatives. Consequently a comparison neighborhood with fewer than $c n$ original marks has a bad-event probability at most $C c/n$. The dependence graph has fixed degree. The local-lemma-conditioned anchor law is well defined, normalized, and factorizes over its actual event components. The number of dense cleanup comparison cells is bounded by
$$
 C(C_t r+m_{\rm fresh}+p_{\rm active})/n,
$$
with extra genuinely fresh causal failures conservatively counted separately. No fresh charge has been assumed for old-owned marks.

Only final affected faces of existing true ancestry or genuine hard/reset causal cones use a normalized central bump about $P_e$, supported in a fixed small ball. An unselected face has its own complete original comparison box free of marks and earlier affected causal cones. Its actual layered map is therefore the original $Q^k$; the actual regular contour comparison in the same root frames gives
$$
 d(Q_e^k(B),P_e(B))\leq C_k n^2\delta_{\rm clean}.
$$
Every accepted sparse conceptual plaquette avoiding original marks has small curvature by the unitary product bound. The four edge comparisons, including selected bump errors, give an actual physically soft final plaquette. A far moderate-only failed box intersecting an unselected comparison face excludes that candidate from success, rather than extending the reset.

The final selected output variable is introduced once as an independent Haar variable at the START of the original finite window. Its conditional normalized kernel is a bounded real function of the original fine variables and actual label/anchor choices. At intermediate integrations this future output is an explicit held real argument; the original raw variables are integrated in the original order, with the bounded function retained coefficientwise. Its finite actual comparison dependency is not frozen merely because it appears in the kernel. At the final affected face the original active input is latent and the selected output is the previously introduced variable. This is exact Fubini with a normalized kernel, not reconstruction of an already integrated original configuration. The scalar estimate of section 3 applies on the predetermined local old-ancestry footprint; no new rarity is needed for intentionally affected regular faces.

### Grace window and sparse boundary interpolation

The next window attempts expiry only on tiles whose full original physical-soft box and fixed recovery/guard/short-dependency collar came from successful cleanup, and whose genuinely unowned exterior fine curvature is below the tiny threshold. Failed cleanup neighbors and reset cones are excluded prospectively, along with genuinely fresh failures, existing active-pair unavailable footprints, dense footprints, long physical components, bad radial cells, and excessive boundary wall mass. Static tile shifts are selected from the normalized good-shift symmetry orbit using old physical labels. No post-selection stochastic change outside a protected success region may retroactively move its boundary. Inside success use the original no-reset $Q^k$; narrow intermediate physical labels are retained as their exact aggregate partition, with actual original curvature staying within the larger broad analytic chart.

For a sparse success region, the ordinary composite minimum at fixed original retained constraints is compared with the actual missing-row action. The true exterior raw variables are fixed. Short continuing frozen components inside a boundary collar may be many and mutually close; an arbitrary frozen loop cannot be restored by a diameter-independent independent-link estimate. Instead use radial-shell interpolation.

For a short component choose a dyadic shell $[r,2r]$. For every frozen component forbid its interval of distances to the shell centre. The sum of lengths of these intervals is bounded by the actual number of frozen edges in the corresponding enlarged shell. If it is less than a fixed fraction of $r$, choose a radial cutoff constant on every component, with derivative bounded by $C/r$. Otherwise enlarge the radius; a last bad shell witnesses $c\ell$ actual frozen edges at the cutoff scale $\ell$. A greedy large-to-small covering has bounded overlap at each dyadic scale; ordered products give a partition $\psi_i$, constant on each frozen component, with $|d\psi_i|\leq C/r_i$.

In common original root frames, let $D$ be the relative raw logarithmic difference between the actual field and the ordinary conditional base. On each box use a root-fixed local Hodge decomposition $D_i=D-d\phi_i$, with
$$
 \|D_i\|_2\leq C r_i\|dD\|_2.
$$
The interpolating variation $z=\sum_i\psi_iD_i$ obeys
$$
 \|dz\|_2^2\leq C\log^2\ell\,E_{\rm collar},
 \qquad
 \|z\|_2^2\leq C\ell^2\log^2\ell\,E_{\rm collar}.
$$
The cutoff weights are constant on the frozen components, so the difference on those components is a gauge gradient. A short component meets at most one final root; fix its gauge constant there. This cancels the corresponding connector gradient. Exact local group restoration leaves a quadratic error in the actual small-curvature chart.

The linear derivative of the original composite one-offset map is
$$
 Q_{\rm lin}^k=T_n+d\Psi_n,
$$
where $T_n$ is the uniform centred line average. The identity follows by telescoping the connector gradients and composing the centred offsets. Each original fine crossing edge contributes to a final face with coefficient at most $n^{-3}$. The final face has $n^3$ exclusive recursive crossing leaves. On sparse success enough are free, so a coherent change of those free crossings corrects the actual final constraint by the local implicit inverse. Its linear energy cost is at most $C\ell^6\log^2\ell E_{\rm collar}/n$; the quadratic nonlinear errors are smaller after the small-cap choice at fixed geometry. This is an energy competitor, not an assertion that all these crossing leaves are independent integration coordinates.

The collar energy is bounded by the actual old owned physical row mass in the shifted wall strip and the tiny unowned fine curvature. Variational comparison at the same original conditional stationary point, followed by the positive-row observation estimate, bounds the extra unowned energy of the actual conditional base by a constant times the competitor energy. With $N$ the current missing canonical rows, the restoration exponent has the form
$$
 C\lambda\delta^2\left[
    \kappa_0^k|N|+
    \sqrt{\log^2\ell\,C_t r_{\rm wall}|N|}
    +\log^2\ell\,C_t r_{\rm wall}
 \right]
$$
plus controlled higher-order and tiny exterior terms, where $\kappa_0<1$ is the ordinary backlift contraction. Choose the good wall fraction sufficiently small and the total pitch sufficiently large to pay this once from the original hard reserve. The estimate concerns current omitted canonical fractions, not the sum of all historically carried latent rows. Long physical components and last bad shells are paid by actual physical mass in disjoint/bounded-incidence boxes; they do not justify declaring an entire signed correlated graph physically bad.

One consistent hierarchy is to choose $t$ a fixed power of $\log(1/\delta)$, then wall fraction $p$ inverse-polynomial in $t$, tile side $R\gg C_t/p$, bad-shell radius $\ell\gg R^4 C_t$, and $n=M^k\gg\ell^6\log^2\ell,R^4 C_t$, with $k=O(\log t)$. The actual finite-window nonlinear constants grow at most $\exp(\mathrm{poly}(k))$; hence the small-cap margins hold for sufficiently small $\delta$. All geometry is fixed before the weak-coupling threshold.

### Correct projected count

Count failed cleanup CELLS, not the number of intermediate anchors inside a future grace tile. Each such cell and its fixed causal/recovery collar meets only a bounded number of projected grace terminal cells and prospective size-$R$ tiles. Each failed grace terminal tile contains at most $C R^4$ distinct FINAL projected token representatives AFTER both windows. The intermediate number of representatives inside a tile need not obey that bound.

The successful grace estimate and the failed terminal-tile count therefore give
$$
 r_{j+2k}\leq
 \left(\theta_g+C R^4C_t/n\right)r_j
 +C_{R,t,k}\sum_{l<2k}(m_{j+l}+p_{j+l})
 =\theta r_j+C\sum_{l<2k}(m_{j+l}+p_{j+l}),
 \qquad \theta<1.
$$
Here $m_l$ are genuine fresh witnesses and $p_l$ are existing active moderate-pair IDs whose unavailable supports caused failure. Their weighted lifetime is at most $k_p$ times the original pair-birth weight; absorption ends the age ID once. Within a window the total projected representatives cannot increase except by actual new hard births, and their current physical support is $C_t$ times that count. Multiplying by the monotone weak clock and summing the recurrence bounds the total weighted waiting cost by original hard and moderate birth budgets. There is no recharge from geometric old marks and no stochastic-lifetime assumption used to pay a $\lambda$-sized loss.

## 6. Absolute local quotient and the common pivot

In a successful grace tile integrate actual short physical variables with a positive local scalar quotient, not a signed conditional partition. Use the original recursive final-block physical tree frame. Define a finite aligned raw reference $\widehat U$ with all internal fine links identity and each fine link crossing a final face $e$ equal to the held final $B_e$ (correct orientation). Every original contour stays inside its two ancestor blocks, and a final face contour crosses its final boundary once. Thus $Q^k(\widehat U)=B$ for the actual original map. The reference depends only on the finite held final links required by the local stencils. It is not the full stationary mean.

On the admitted nonwinding grace patch, local tree loops and common face-path fillings give distance $C_k\operatorname{poly}(t)\delta$ from this reference for actual independent raw variables. The ordinary conditional base fixing the actual exterior has the same margin. The original composite absolute chart, built by the exclusive active chains and exact local tree-frame transports, has fixed finite-window sup and mixed derivative bounds $C_k=\exp(O(\operatorname{poly}(k)))$, independent volume. Choose a fixed absolute raw product neighborhood of radius
$$
 r_{\rm abs}<\rho_b/(100 C_k^2)
$$
inside the actual local inverse chart, with the physical small-cap margin much smaller. Here $\rho_b$ is the ordinary larger broad high cutoff radius. Let $\chi_\Omega$ be a smooth flat-top product equal to one on the admitted actual inputs and a conditional ordinary Gaussian neighborhood, supported inside this absolute raw neighborhood.

Every dummy raw value in this neighborhood at the same held exterior and original final constraints has every affected original intermediate relative high coordinate inside the broad cutoff, by the actual composite chart sup/Lipschitz and actual regular mean estimates. Conversely an ordinary dummy outside the flat top must have an actual relative high displacement at least a fixed $c_k r_{\rm abs}$ on a corresponding original stencil. Otherwise inverse reconstruction from the original hierarchical high coordinates places it inside the flat top, contradiction. Long stationary-mean cutoff dependence is kept by the exact smooth cutoff expansion, not absorbed into an arbitrary moving denominator.

At fixed all exterior real raw $y$ let
$$
 Z_I(y)=\int \chi_\Omega(x)e^{-\lambda A_{I,\mathrm{short}}(x,y)}
                     J_{I,\mathrm{short}}(x,y)\,dx>0,
$$
and let $J_I[f](y)$ denote the same actual selected short integral including the original local signed/Grassmann coefficients $f$ and its actual selected domain/guards. The selected input lies in the flat top, so the extra cutoff does not change it. Then
$$
 J_I[f](y)=
 \int \chi_\Omega(x')e^{-\lambda A_{I,\mathrm{short}}(x',y)}
 J_{I,\mathrm{short}}(x',y)
 \frac{J_I[f](y)}{Z_I(y)}\,dx'.
$$
The ratio is a bounded real coefficient on its actual finite short exterior arguments and explicit selected graph supports, with Grassmann coefficients retained. The bound is the positive scalar variational restoration estimate above, not a signed conditional probability or a scalar estimate subsequently asserted to be analytic. The denominator depends only on actual finite held real arguments and a fixed absolute domain. Its complement in the ordinary broad reference is a genuine ordinary Gaussian high tail, a signed real reference correction with no replaced physical guard, compact held slot, owned row or new hard token.

All long original scalar factors are retained in the actual numerator. If the dummy is integrated with the full ordinary covariance, the matching $+A_{\rm long}(x')$ compensator is a separate exact marked factor; it does not repeat the original long action at the actual $x$. Every short crossing-owned row uses its literal original dependency: if it stays exterior fix its actual $y$; if integrated include it once in the local numerator. Correlated quotients remain joint.

The fermionic high pivot is chosen once. For arbitrary gauge-dependent intermediate noises, take complete actual high/noise blocks touching the unknown local gauge core and a fixed collar. Pad their raw high pairs by identity Gaussian in both the ordinary dummy and selected coefficient algebra. Keep original actual core/crossing Dirac and noise couplings as marked polynomials; the outer high matrix is the complete-block principal restriction. Scale-dependent low Schur terms, normalized noise constants and the actual Berezin endpoint convention are carried exactly. There is neither a separate signed quotient per core nor a second determinant evaluated on dummy fields. The complete-block reference, local accretive exterior gap and mixed Gram/minor expansion of section 3 bound its finite near replacement by the actual number of generator slots. All untagged quantum coefficients outside the affected dependency support remain the original ordinary coefficients.

The fixed absolute flat top and strictly interior conditional Gaussian ball are also important for parameter continuity: their finite held aligned frames and the smooth physical partitions of unity do not introduce a moving sharp-domain discontinuity into the finite-horizon shooting map.

## Scope of the supporting estimates

These constructions give the physical ownership, actual selected-reference normalization, finite-age moderate-pair absorption, and two-window lifetime parts of the finite weak-horizon induction. The ordinary high coefficient, real-source projection and mature analytic emission estimates are assembled in [Source maturation](source_maturation.md); the complete induction statement and its limits are in [Finite-horizon compact normalization](compact_normalization.md). These remain paper-level proof materials. In particular, the lifetime estimate does not by itself prove global physical small-field probability, and an exact partition-only marked map does not preserve every original observable on individual configurations.

Even a complete finite weak-horizon normalization leaves the terminal physical signed trace comparison, continuum identification, physical spectral counting and matching quantum memory estimates to be established. No such conclusion is inferred from this note alone.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
