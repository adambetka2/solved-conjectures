# Local shape inverse and connected normalization

**Analytical partial results, not Lean-verified.** The following finite-dimensional theorem applies to the actual prospective high-coordinate list of [Compact normalization](compact_normalization.md), once its selected precision, gap and labelled support conditions are verified. No smallness of the selected-minus-ordinary precision is required. The theorem does not establish those physical conditions for every history.

## Weighted matrix algebra

Let the finite slot set have uniformly bounded real fibre dimension and four-dimensional polynomial ball growth. Each block of a matrix has a sum of coefficients with connected labelled carriers containing its endpoint roots and actual raw argument support. Write
$$
 \|A\|_\nu=\max\left\{\sup_x\sum_{y,\gamma}e^{\nu|\gamma|}\|A_{xy,\gamma}\|,
 \sup_y\sum_{x,\gamma}e^{\nu|\gamma|}\|A_{xy,\gamma}\|\right\}.
$$
Here $|\gamma|$ is a connected support length, not just endpoint distance. Absolute coefficients are bounded on their declared real or regular complex domain. Matrix multiplication attaches carriers at the shared endpoints; using additive lengths to majorize the union makes this norm submultiplicative.

In one actual common prospective chart let $H_0$ be the ordinary positive precision and $H_1=G_O\oplus I_D$ the admitted selected free precision, with the appropriate exact common ordinary correction included in $G_O$ and with the genuinely removed dummy directions $D$. Suppose
$$
  H_s=(1-s)H_0+sH_1\ge mI,\qquad
  \|H_s\|_\nu\le K,\qquad 0\le s\le1,
$$
uniformly in lattice volume and the weak horizon. Suppose $\Delta=H_1-H_0$ has actual marked support labels, with
$$
  \sum_{x,y,\gamma}e^{\nu|\gamma|}\|\Delta_{xy,\gamma}\|\le C h,
$$
where $h$ counts genuine changed physical stencils. This condition includes actual selected nominal and frame dependencies, not all historical latent variables. The matrices are fixed when integrating the free Gaussian.

## Local inverse theorem

Truncate the **labelled hulls** symmetrically at length $L$ to obtain $T_s$. The remainder has operator norm at most $K e^{-\nu L}$, so for large $L$, $T_s\ge mI/2$. Every principal restriction inherits this gap. It has a uniform inverse entry bound
$$
 \|(T_s[I]^{-1})_{xy}\|\le C e^{-c d(x,y)}.
$$
Indeed, conjugate by the diagonal weight $e^{c d(\cdot,y)}$. The Schur norm of the resulting perturbation is $O(Kc)$ for $c<\nu/2$, using
$|e^{c(d(x,y)-d(z,y))}-1|\le c d(x,z)e^{c d(x,z)}$.
Choose it below $m/4$, use the inverse norm bound, then extract the block. The same argument applies on actual regular complex tubes with a uniformly small additional perturbation; rough external arguments remain real.

For each column $y$ put $I_y=B(y,R)$, with $R=4L$, and define
$$
 D_{s,xy}=1_{x\in I_y}(T_s[I_y]^{-1})_{xy}.
$$
Each such local inverse coefficient depends only on the short label functions in the enlarged fixed ball $B(y,R+L)$ and their declared local stencils. Regard the whole patch as a single bounded real coefficient when it reads a true real shape; no inverse path expansion inside it is needed. A patch without any changed short label agrees with the ordinary patch. Bounded real extensions may be used outside the admitted domain; inverse identities are asserted only on the original admitted configurations. No arbitrary rough argument is differentiated.

Set
$$
 E_s=H_sD_s-I=E_s^{\rm near}+E_s^{\rm far},\qquad
 E_s^{\rm near}=T_sD_s-I,\quad
 E_s^{\rm far}=(H_s-T_s)D_s .
$$
For $x\in I_y$ the near residual is identically zero by the local inverse equation. Group this exact cancellation before taking absolute coefficients. Otherwise,
$$
 E_{s,xy}^{\rm near}=\sum_{z\in I_y}T_{s,xz}D_{s,zy}.
$$
Every nonzero summand has $d(z,y)\ge R-L$. Polynomial ball growth and the exponential inverse bound give absolute row and column sums at most $C(1+R)^C e^{-c(R-L)}$. For the row estimate only $y$ within $R+L$ of $x$ occur. The far residual is bounded by the weighted truncation remainder times the weighted norm of $D_s$.

A complete local patch has connected carrier length at most $C_0(R+L)^4$ with the finite stencil incidence included. Fix $R$ sufficiently large, then choose a constant $0<\mu\le\nu/2$ with $\mu C_1(R+L)^4\le1$. The full patch weight is bounded. Consequently
$$
 \|E_s^{\rm near}\|_\mu+\|E_s^{\rm far}\|_\mu<1/2,\qquad \|D_s\|_\mu\le C .
$$
The exact connected expansion is
$$
 H_s^{-1}=D_s\sum_{k\ge0}(-E_s)^k,\qquad \|H_s^{-1}\|_\mu\le 2\|D_s\|_\mu.
$$
Each term connects its actual carriers through shared endpoints. The small parameter is the boundary residual, not $\Delta$. For short periods use actual periodic labels, including winding dependencies; the estimates have no ambient volume price.

## Marked covariance and scalar determinant

Keep the existing ordinary inverse and determinant programme for all genuinely ordinary terms. For the selected correction use
$$
 H_1^{-1}-H_0^{-1}=-H_1^{-1}\Delta H_0^{-1},\qquad
 \log\det H_1-\log\det H_0=\int_0^1\operatorname{Tr}(H_s^{-1}\Delta)\,ds .
$$
Insert the local inverse expansion only into the change. Every connected term contains an actual $\Delta$ label. The weighted absolute trace sum is at most $C_\mu h$, by the inverse row bound and the assumed change-label sum. Expanding the normalized determinant ratio using the exponential series therefore costs at most $e^{C_\mu h}$ in absolute coefficients, not an ambient-volume factor. The selected free and identity dummy Gaussian have exactly their declared dimension normalizations. On a matched original branch a finite difference of local inverses obeys the exact resolvent identity on the same local box; the residual series telescopes with the same norm bounds. Unmatched raw guards are not differentiated.

The ordinary nonlinear scalar response to the covariance change uses the common, genuinely shared ordinary factors only. Convex interpolation of the two covariances remains positive. A selected real patch may depend on several original shape labels jointly; it does not introduce independent copies of their original histories or physical charges.

## Geometry-dependent label norm and refinement

A fixed physical stencil can have a larger real decoration than its primitive endpoint path. Distinguish the fixed endpoint weighted absolute row bound $K_e,\nu_e$ from the full raw-carrier norm. If each primitive graph vertex adds a connected raw decoration of size at most $F(t)$, polynomial in the fixed physical geometry $t$, then a skeleton of length $\ell$ has complete length at most $C F(t)(\ell+1)$. A bound at full-label exponent $\nu_l\le\nu_e/(2CF(t))$ follows from the actual primitive bound. More generally keep an explicit $K_l$ at $\nu_l$.

Use the fixed endpoint norm to obtain $c$ in the principal estimate, and choose $L\ge C(1+\log(2+K_l))/\nu_l$, $R=4L$. If $\nu_l^{-1}$ and $\log(2+K_l)$ grow polynomially in $t$, then $R$ does too. The graph localization radius is a real coefficient decoration only, not a physical held halo. Choosing $\mu\le\min(\nu_l/4,[C_1(R+L)^4]^{-1})$ preserves the above inverse argument with bounded patch weight. This avoids requiring the physical blocking pitch to be chosen after a weak graph exponent.

For actual released connected carriers of [Source maturation](source_maturation.md), keep the weak weight $e^{-\mu \ell}$ until enough genuinely ordinary projection steps have elapsed. A connected fine skeleton can be traversed with length at most twice its edge count. Divide the traversal into segments of length $M$; each lies in a fixed-number union of parent cells. Fixed next-stencil enlargement changes only this fixed constant. In the actual allowed source chart this gives the projected skeleton estimate with old contraction $0<\rho<1$ and fixed root cost $d_0$. With new paid strong attachment lengths $A_j$,
$$
 \ell_k\le\rho^k\ell_0+\frac{d_0}{1-\rho}
            +\sum_{j=1}^k\rho^{k-j}A_j .
$$
Let $\nu$ be the required strong ordinary exponent and $\nu_a>\nu$ the spare attachment exponent. Choose fixed $k_0$ with $\nu\rho^{k_0}\le\mu/4$. The strong weight at emission is then paid by the old weak and new strong weights with residual bound
$$
 e^{\nu\ell_{k_0}-\mu\ell_0-\nu_a\sum A_j}
 \le e^{\nu d_0/(1-\rho)}
       e^{-3\mu\ell_0/4-(\nu_a-\nu)\sum A_j}.
$$
The sum of intermediate lengths is at most $(\ell_0+\sum A_j+k_0d_0)/(1-\rho)$. Thus choose the per-length expense below $(1-\rho)\min(\mu/8,(\nu_a-\nu)/4)$, and pay the fixed root costs by the large-carrier threshold or the original small-cycle reserve. Ordinary connected attachments cost $e^{C g\ell(\log w)^4}$, which fits for $w$ sufficiently large. If $\mu^{-1}$ grows polynomially in $t$, then $k_0=O(\log t)$; no change of $M$ is needed. Actual new weak shape labels are paid additions while physical ownership is live. A new genuine merger may restart the cycle under its separate reserve; a strong ordinary attachment does not restart it. For a small carrier the strong finite support cost can instead enter its sublinear PW main reserve, with returns measured from cycle start. Truly held or blocked variables remain in their actual carrier.

These calculations require the literal projected-support inequality on actual raw carriers. The length bound does not itself justify discarding a true frame, reconstructing a free input, or declaring a real source analytic.

## Scope and formalization

The matrix result removes the small-selected-difference condition for admitted positive, actual label-local shapes. It needs the true uniform gap, endpoint incidence and actual selected coefficient support; [Held wall](held_wall.md) treats the one-shell nominal on complete soft stencils. The delayed weight transfer needs the actual source geometry and its paid additions. Neither theorem establishes the exhaustive compact-history induction. Formalization should first lock the finite matrix identities, absolute weighted algebra, principal inverse and residual norm; then lock the geometric length recurrence and transfer inequality independently. The physical hypotheses must be verified by the actual shell theorem, not inserted as a definition of successful normalization.

Localized inverse and random-walk methods are classical; see [Bałaban](https://doi.org/10.1007/BF01229380), [Bałaban–Imbrie–Jaffe](https://uva.theopenscholar.com/files/john-imbrie/files/effectiveaction.pdf) and [Dimock](https://arxiv.org/abs/1712.10029). No priority claim is made for those methods.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
