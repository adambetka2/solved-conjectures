# Replica determinants

**Analytical lemmas independently reviewed on paper under the stated regular-shell assumptions; not Lean-verified.** These supply winding estimates in a time-period comparison, not a proof of inherited regularity or a pressure theorem for the actual continuum. Matrix-function locality is standard (see [Benzi–Razouk](https://etna.ricam.oeaw.ac.at/volumes/2001-2010/vol28/abstract.php?pages=16-39)); the point here is the mesh-uniform formulation and the exact gauge and fermion shell interfaces.

## Preconditioned high fermion

Consider covers of temporal lengths $P,2P$ on the same spatial torus with common lifted coefficients and compatible unitary seams, using the physical time mesh measure $\tau$. The actual kernel $H(t,x;s,y)$ acts with $\tau$-weighted summation, not counting measure. For regular high operator $A=A_0+V$ assume uniform inverse and bounded $V$; anchor $A_0=\beta\partial_{\rm seam}+m_0$ or its temporal Wilson version, $m_0>0$ fixed. The preconditioned $K=I+H$, $H=G_0V$, $G_0=A_0^{-1}$, has uniformly bounded norm and inverse since $K^{-1}=I-A^{-1}V$. Require common-lift weighted row/column and kernel supremum of $H$, with exponential weight in unwrapped temporal distance. The massive anchor is site diagonal with one-sided exponential kernel, uniformly bounded in physical time measure. For bounded time-local spatial operators and fixed slab averaging kernels with these weighted row/column bounds, $G_0V$ has the required supremum and weighted rows. Arbitrary bounded nonlocal operators need not.

Put $B=I-K^*K/\Lambda^2=bI+C$, $\Lambda>\max(1,\|K\|)$, $b=1-\Lambda^{-2}$, $C=-\Lambda^{-2}(H+H^*+H^*H)$. On both finite covers $\|B\|\le q<1$ by the singular gap. The HS square of $H$ and $C$ is bounded by $C P V_s$ (one weighted kernel supremum times row sum), independent of $\tau$. The exact identity
$$
\log|\det_2 K|=\tfrac12\operatorname{Tr}H^*H-\tfrac12\sum_{j\ge1}\operatorname{Tr}(B^j-b^jI-j b^{j-1} C)/j
$$
subtracts the large mesh-dependent identity and first-order trace. For short powers, expand in $C$. All genuine products of kernels have exact lifted paths; zero winding coefficients at matching roots agree between covers. Nonzero winding pays $e^{-\mu P}$ using weighted path length, with one weighted kernel supremum and remaining weighted rows controlling the diagonal in physical time measure. The binomial sum costs at most $A^j$ for fixed $A>1$. For long powers,
$$
B^j-b^j I-jb^{j-1} C
=j(j-1)C\int_0^1(1-s)(bI+sC)^{j-2}ds\,C.
$$
This has trace norm at most $C j^2 q_0^{j-2} P V_s$ where $q_0=\max(b,q)<1$ (no factor $1/\tau$). Split $j$ proportional to $P$. The difference of log det₂ per root physical volume is $O(e^{-cP})$; restoring linear $\operatorname{Re}\operatorname{Tr}H$ uses exact lifted diagonal winding and the same kernel bound. The anchor free determinant has explicit extensive local terms plus $O(V_s e^{-m'P})$ from its massive twist-dependent thermal factors, including the actual discrete anchor time convention. The full regular log-modulus replica error is $O(V_s(1+P)e^{-cP})$, with no temporal mesh loss. The common lift must obey both seams; no infinite-lift gap was assumed in this two-cover proof.

For phase: if there is a common anchored path $K_z=I+H_z$ uniformly invertible on both covers, with the same weighted kernel bounds for $H_z,H'_z$, then the complex log branch continued from the common reference compares by
$$
\partial_z\log\det_2 K_z=-\operatorname{Tr}(K_z^{-1}H_zH'_z)
=-\Lambda^{-2}\sum_{j\ge0}\operatorname{Tr}(B_z^j K_z^*H_zH'_z).
$$
Short paths have the same winding bound; long terms use two HS factors and spectral contraction, then integrate $z$. This includes the complex log only on the stated uniformly invertible path, not through zero determinants. Endpoint singular gaps alone control modulus only.

### Actual cover density for arbitrary periodic retained fields

If each admissible periodic retained field has these uniform gaps on all integer replicated covers, compactly supported test vectors on the lift and weighted tail approximation give the same lower bounds for the lift operator and adjoint, hence lift invertibility. Define local density from the diagonal trace in the det₂ series directly on the lift. The long-power diagonal is uniformly bounded by $Cj^2q_0^{j-2}$ by factoring its two endpoint smoothing kernels and using their L² rows and columns. For the complex derivative use cyclic order $H'_z B_z^j K_z^*H_z$ so the endpoint smoothing kernels again bound individual diagonals. Linear and anchor terms retained explicitly. For each periodic retained $B$ separately, the exact finite shell factor equals integral of its own lifted density plus the above winding remainder. Different retained backgrounds at the two periods need not be replicas of each other. Only scalar extensive terms are canceled; field-dependent cover densities must be incorporated in the effective action.

To conclude quasi-local dependence on the background additionally require actual connected-hull coefficient representation with exponential reserve: changing background beyond distance $R$ affects only short path coefficient hulls reaching that region, giving $Ce^{-\mu R} A^j$, then long pointwise tails. Matrix off-diagonal decay alone does not establish this background locality.

## Coercive high Gaussian form

The same method covers more general regular quadratic Hessians. In dimensionless shell units let $D$ be actual forward bridge derivative (possibly rectangular, including Dirichlet slab interiors and finite endpoint variables), and consider
$$
L=D^*MD+D^*B+B^*D+C.
$$
Assume $M$ uniformly positive definite, time-local with bounded exponential spatial rows, $B,C$ bounded local/averaging kernels as above, and the actual form coercivity $L\ge c(1+D^*D)$ on the high free coordinate space on compared finite covers. No pointwise positive potential is needed. The selfadjoint saddle
$$
\mathcal S=\begin{pmatrix} C-B^*M^{-1}B & D^*+B^*M^{-1}\\ D+M^{-1}B & -M^{-1}\end{pmatrix}
$$
has Schur complement $L$ and $\log\det L=\log|\det\mathcal S|+\log\det M$. Eliminate $v=M Du+Bu-Mh$ from $\mathcal S(u,v)=(f,h)$; $L u=f+D^*Mh+B^*h$ has dual form bound $C(\|f\|+\|h\|)$, so coercivity gives uniform $\|u\|+\|Du\|$ and then $\|v\|$. Anchor $\mathcal S_0=\begin{pmatrix}m&D^*\\ D&-m\end{pmatrix}$ squares to the two massive second-order operators. Its discrete time geometric resolvent kernel on the lift is $e^{-\alpha|n|}/(2m\sqrt{1+(m\tau/2)^2})$, $\alpha=2\operatorname{arsinh}(m\tau/2)$; first derivatives have uniform bounded kernels. Dirichlet bridge and edge Neumann versions follow by reflected images on fixed nonzero shell slabs, and endpoint variables have a fixed shell-time weight with zero derivative. Anchor determinant local slab terms cancel on common cover. $\mathcal S_0^{-1}\mathcal S$ fits the same preconditioned determinant argument. Time-local $M$ factor cancels by exact replication. A smoothing nonlocal metric $M=M_0+E$ can also be handled if the time-local part has uniform positive bounds, $E$ has weighted sup and rows, and replicated inverses are uniformly bounded: use $M^{-1}=M_0^{-1}-M_0^{-1}EM_0^{-1}+M_0^{-1}EM^{-1}EM_0^{-1}$ and weighted inverse L² bound to control the smoothing correction, and compare det$(I+M_0^{-1}E)$ by the same det₂ argument. A weighted Schur bound and abstract spectral gap alone do not ensure mesh-uniform weighted absolute inverse rows for arbitrary nonlocal metric.

These lemmas give absolute shell winding cost $C(L/u)^3(1+\beta/u)e^{-c\beta/u}$ at spatial shell $u$ if the stated kernels, finite-cover coercivity, coordinate normalization and common local lift hold uniformly in units of $u$. This is summable down to a fixed physical scale. Verifying these structures for the **inherited interacting regular action**, and controlling signed compact cores and marginal flow, remains open. This section does not claim that the actual arbitrary nonlinear field action satisfies these assumptions.

## Physical pressure interface

Let $F_a(\beta)=\log\operatorname{Tr}e^{-\beta(H_a-E_0(a))}$, $D_a=2F_a(\beta)-F_a(2\beta)$ (equal to unshifted doubled trace ratio). If uniform sufficiently resolved $D_a(\beta)\sim(2-2^{-3})A L^3\beta^{-3}$, exact dyadic recursion $F_a(\beta)=D_a(\beta)/2+F_a(2\beta)/2$ gives $F_a(\beta)\sim A L^3\beta^{-3}$; tail bounded by monotonicity and a fixed-temperature bound. A Gibbs exponential tilt using $F_a((1\pm\delta)\beta)$ concentrates energy around $3AL^3\beta^{-4}$ in relative fixed-width bands, with exponentially small failure. The upper $\log N(E)\le\beta E+F_a(\beta)$ and lower from that Gibbs band's probability give
$$
\log N(E)\sim\frac{4A^{1/4}}{3^{3/4}}(LE)^{3/4},
$$
provided physical temperature can vary or compatible rounding has vanishing relative error. Matching thermal order estimates alone give matching count/storage order, and optimal memory constants require separate operational analysis. The hypothesis on $D_a$ for actual continuum QCD is outstanding, not supplied by the replica lemma or terminal pressure alone.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
