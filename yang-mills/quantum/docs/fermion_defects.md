# Fermion defect factorization

**Analytical first-shell identities; not Lean-verified.** These extend the actual [Fermion blocks](fermion_blocks.md) at a fixed blocking scale, not a completed coupled renormalization flow. For a finite time discretization let $D$ denote the Wilson fermion operator and $Q$ the normalized gauge-covariant spatial tree transport average on each time slice. The high Gaussian block $H=D+\alpha Q^*Q$ is invertible by the accretivity of its Wilson Laplacian real part plus the tree Poincaré inequality on each block. This holds for arbitrary compact unitary gauge histories, and a fixed range of sufficiently small negative dimensionless bare masses; the individual high determinants can be kept positive by the $\gamma_5$-symmetric accretive homotopy. The low Schur operator and retained Grassmann interactions are not assumed positive.

Fix a repaired reference history and write its high operator and inverse as $H_0,G_0$. For disjoint enlarged supports $S_i$ of separated defects, identify the changed temporal seam domains by local unitary buffers, and write $H=H_0+\sum_i V_i$ with $V_i$ supported on $S_i$. Each hybrid obtained by including a subset of the $V_i$ is a high operator of an admissible history, uniformly accretive and with exponentially local inverse. The same inverse estimates hold in a sufficiently small complex tube by Neumann perturbation.

Let $S=\oplus S_i$, $V=\oplus V_i$. Finite determinant reduction gives
$$
\det H/\det H_0=\det_S(I+G_{0,SS}V).
$$
Set $A_i=I+G_{0,ii}V_i$. The resolvent identity gives $A_i^{-1}=I-G^{(i)}_{ii}V_i$ with $G^{(i)}=(H_0+V_i)^{-1}$, hence a uniform exponentially weighted bound. Factor
$$
I+G_{0,SS}V=A_{\rm diag}(I+N),\qquad N_{ii}=0,\quad N_{ij}=A_i^{-1}G_{0,ij}V_j.
$$
At sufficiently large fixed separation of enlarged supports, the weighted row and column sums of $N$ are less than $1/2$: every cross-support Green factor carries exponential decay across the separation, and the sum over all sites outside that distance is bounded independently of volume or the number of domains. Consequently
$$
\log(\det H/\det H_0)=\sum_i\log(\det H_i/\det H_0)
+\sum_{k\ge2}\frac{(-1)^{k+1}}k\operatorname{Tr}N^k .
$$
The logarithm follows the nonvanishing analytic branch. Cross cycles are absolutely locally summable; at least two off-diagonal factors are Hilbert–Schmidt on bounded spacetime cells and the others have uniform operator bounds. The single-domain factors are estimated separately by their local support volume using the actual high inverse. The connected cycle contribution has a trace-class continuous-time limit where the local time-kernel bounds hold; the individual diagonal factors require the one-sided Green normalization, not an infinite identity trace.

The retained low Schur correction has the exact expansion
$$
G_H=G_0-G_{0,\cdot S}V(I+N)^{-1}A_{\rm diag}^{-1}G_{0,S\cdot}.
$$
Its resolvent series is an absolutely convergent family of open defect-to-defect chains with exponentially decaying endpoints on the retained field; changes in $Q$ add local endpoint factors. This proves first-shell locality of separated-defect interactions and retains the actual low source, without dividing by the low determinant.

## Unchecked joint signed-shell candidate

For full defect resummation, choose a common primitive-label space and clip bad primitives locally to bounded reference values. The regular fermion monomers are then the same function of clipped labels in actual and reference integrals. Expand the actual-minus-reference **signed measures**, not merely their normalizing constants; domains selected by a fermion defect decoration must be marked actual, with all insertions integrated jointly. Divide by the explicit Gaussian conditional denominator, not the potentially vanishing reference interacting integral.

For the cross cycles and open chains one can interpolate their pair couplings $s_{ij}$, with each off-diagonal $N_{ij}$ and direct endpoint propagator multiplied by the corresponding slot. The correction factors across disconnected slot components. Complex radii of order $c\exp(\gamma\,\operatorname{dist}(S_i,S_j))$ preserve the weighted norm bound by spare exponential decay. A forest interpolation and Cauchy estimate, using each tree slot once, give connected defect-domain weights bounded by
$$
e^{C\sum_i|S_i|}C^{k-1}e^{-\gamma\sum_{\text{tree edges }ij}\operatorname{dist}(S_i,S_j)}.
$$
Thus a rare defect factor is paid once per domain, not per repeated visit of a fermion cycle. In a Peierls regime the exponential support costs can be absorbed in rare-domain weights, and rooted domain attachment sums are finite. The signed-measure formulation permits external even Grassmann source insertions. The combined Gaussian-forest and hybrid-support bookkeeping, including reference repair dependence and the inherited interacting norm, is still unchecked; no full first-shell resummation or all-scale critical-mass flow is claimed.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
