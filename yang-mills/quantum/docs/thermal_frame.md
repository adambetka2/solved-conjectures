# Physical thermal frame

**Paper-level analytical result conditional on the physical relative heat trace within its paper-level scope; not Lean-verified.** The decomposition is the standard thermal pure-state construction (White, [arXiv:0902.4475](https://arxiv.org/abs/0902.4475)); the application here is a uniform finite-data and quantum-register bound for the actual compact pure-gauge Hamiltonian.

Let $K_t$ be the physical heat kernel, $A=H-E_0\ge0$, $Q(\beta)=\operatorname{Tr}e^{-\beta A}$. Set
$$
\phi_x=\frac{K_{\beta/2}(\cdot,x)}{\sqrt{K_\beta(x,x)}},\qquad
p_\beta(dx)=\frac{K_\beta(x,x)\,dx}{\operatorname{Tr}e^{-\beta H}}.
$$
Semigroup composition gives unit norm and mean projector $e^{-\beta A}/Q(\beta)$. Both definitions are independent of ground energy. The identity also holds for matrix-valued kernels by sampling configuration and Fock label together; no uniform coupled heat trace is asserted.

Let $P=\mathbf1_{[0,2\Lambda]}(A)$ and $p_*=\exp(-2\beta\Lambda)/Q(\beta)$. Draw m independent labels, define $Jc=m^{-1/2}\sum_j c_j\phi_{x_j}$. Every projected summand lies between zero and identity and has expectation at least $p_*P$. Matrix Chernoff gives
$$
PJJ^*P\ge(p_*/2)P,\qquad
m\ge Cp_*^{-1}(\log\operatorname{rank}P+\log(1/\eta))
$$
with probability at least $1-\eta$. Also $\|J\|\le1$ and $\operatorname{Tr}J^*J=1$. The inverse on projected range has norm at most $\sqrt{2/p_*}$. By [physical capacity](physical_capacity.md) for pure 2+1 SU(N) at resolved compatible meshes choose $\beta\asymp(L^2/\Lambda)^{1/3}$ to obtain
$$
\log m=O((L\Lambda)^{2/3}+\log(1+\log(1/\eta))).
$$

For a vector in band $[0,\Lambda]$ choose coefficients with $PJv=e^{\tau A}\psi$, $\|v\|\le\sqrt{2/p_*}e^{\tau\Lambda}\|\psi\|$. In filtered frame $J_\tau=e^{-\tau A}J$, tail form norm is bounded by $C\sqrt{\Lambda/p_*}e^{-\tau\Lambda}\|\psi\|$ for $\tau\Lambda\ge1$. Choose $\tau\Lambda\ge\log(C/(\delta\sqrt{p_*}))$. Pruning its Gram at $\gamma\le c\delta^4p_*^2e^{-4\tau\Lambda}$ preserves form approximation by spectral filter and Cauchy–Schwarz. The finite Ritz evolution from [Filtered dynamics](filtered_dynamics.md) yields band error $C\delta(1+\Lambda T)$, using Lambda of order $E/\epsilon^2$ for the input energy constraint.

The actual normalized matrix needs no subtraction of ground energy:
$$
G^H_{ij}=m^{-1}\frac{K_{\beta+2\tau}(x_i,x_j)}{\sqrt{K_\beta(x_i,x_i)K_\beta(x_j,x_j)}},
\qquad \widehat G=G^H/\operatorname{Tr}G^H.
$$
The same normalized matrix is obtained using A. Its unnormalized A-trace lies in $[p_*/2,1]$ because the ground band is covered. Buffered pruning of the normalized Gram at gamma therefore retains actual eigenvalues at least $\gamma p_*/2$ and discarded actual eigenvalues at most $2\gamma$. Put $\widehat K=-\frac12\partial_\tau\widehat G$. Orthonormalizing the retained Gram gives $\widehat G^{-1/2}\widehat K\widehat G^{-1/2}$ equal to the compressed Hamiltonian up to a scalar (an irrelevant global phase). Uniform derivative and finite difference bounds follow from $\|A^je^{-2\tau A}\|\le C_j\tau^{-j}$ and trace lower bound. This requires only $O(m^2)$ normalized matrix data at finitely many Euclidean times and a cutoff-independent quantum register at fixed physical parameters and accuracy.

**Boundary of the result.** Sampling the actual microscopic thermal diagonal, storing the endpoint configurations and estimating normalized kernels with controlled precision are separate tasks. This does not bound the time or total classical-plus-quantum memory needed to generate that data, does not prepare the vacuum without an oracle, and does not prove efficient physical-scale encoding and decoding. Extending to interacting 3+1 QCD requires its own physical relative heat trace and constructive state-preparation bounds. Neither thermal decomposition nor matrix concentration is claimed as new.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
