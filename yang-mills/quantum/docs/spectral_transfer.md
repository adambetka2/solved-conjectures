# Spectral and register transfer

**Analytical information theorem and conditional spectral implication, not Lean-verified.** The operational statement below is for a coherent quantum register without free preshared entanglement. It is not a statement about total implemented workspace, circuit complexity, or vacuum preparation. Applying the spectral implication to 3+1-dimensional interacting QCD still requires its actual cutoff-uniform physical heat trace.

## Exact fixed-error register coefficient

Measure energy above the ground energy, so $H\ge0$ has a unit vector $u_0$ with $Hu_0=0$. Assume $N(\Lambda)=\operatorname{rank}\mathbf1_{[0,\Lambda]}(H)<\infty$ for each finite $\Lambda\ge0$. Encode and decode every state of mean energy at most $E$, including states with an untouched arbitrary reference, through an $m$-dimensional transmitted quantum register. Require error at most $\epsilon\in(0,1)$ in half trace distance. Classical assistance is allowed, but not a preshared-entanglement bypass. Set
$$
f(p)=\frac{p+\sqrt{4p-3p^2}}2,\qquad
p_\epsilon=\frac{1+\epsilon-\sqrt{1+2\epsilon-3\epsilon^2}}2.
$$
The function $f$ is increasing on $[0,1]$ and $f(p_\epsilon)=\epsilon$.

Projection onto $P=\mathbf1_{[0,E/p_\epsilon]}(H)$ with a discarded-branch replacement by its ground vector gives $m\le N(E/p_\epsilon)$. Indeed a purified input decomposes as $\sqrt{1-q}u+\sqrt q v$ across the spectral cut, with $q\le p_\epsilon$ by the energy bound. The difference between the ideal pure density and its subnormalized projected part has two-dimensional compression
$$
\begin{pmatrix}0&\sqrt{q(1-q)}\\\sqrt{q(1-q)}&q\end{pmatrix}.
$$
Its single positive eigenvalue is $f(q)$. Subtracting the positive discarded replacement cannot increase its positive trace; the resulting difference has trace zero, so the half trace distance is at most $f(q)$. Purification and partial trace contraction handle all mixed inputs and references.

For a lower bound fix $p_\epsilon<p<1$ and let $D=N(E/p)-1$. The dimension lower bound is trivial for $D=0$. For $D\ge1$ use $\psi=\sqrt{1-p}u+\sqrt p v$, where $u$ is the ground vector with reference flag zero and $v$ is maximally entangled on $D$ other spectral vectors and an orthogonal reference sector. The mean is at most $E$. The decoded $\sigma$ has unchanged reference marginal with exact high-sector probability $p$ and Schmidt number at most $m$. Therefore
$$
\langle u,\sigma u\rangle\le1-p,\quad
\langle v,\sigma v\rangle\le pm/D,\quad
|\langle u,\sigma v\rangle|\le\sqrt{p(1-p)m/D}.
$$
The second bound follows by projecting each Schmidt-rank-$m$ component onto the high reference sector, applying the maximal-entanglement overlap bound and summing the exact sector weights. Take the positive eigenvector of $|\psi\rangle\langle\psi|-(1-p)|u\rangle\langle u|$ as a one-outcome test; its eigenvalue is $f(p)$. Then error at least
$$
f(p)-pm/D-\sqrt{p(1-p)m/D}
$$
is forced. Thus for $m\le D$,
$$
m\ge D\left(\frac{f(p)-\epsilon}{p+\sqrt{p(1-p)}}\right)^2 ;
$$
the other case is immediate. If $\log N(\Lambda)\sim K\Lambda^\alpha$, $K,\alpha>0$, take the upper/lower bounds and then $p\downarrow p_\epsilon$. The exact leading optimal register cost is
$$
\log_2 m(E,\epsilon)\sim \frac{K}{\log2}(E/p_\epsilon)^\alpha
$$
at fixed error, and $p_\epsilon\sim\epsilon^2$ as error tends to zero. This statement remains uniform for sufficiently resolved compatible refinements if the counting asymptotic is uniform there. It supplies no efficient encoding or decoding algorithm.

## Quantitative transfer of physical thermal error

Let $H_a-E_0(a)$ be the actual same-bare nonnegative Hamiltonian, and $F_a(\beta)=\log\operatorname{Tr}e^{-\beta(H_a-E_0(a))}$. Suppose in a resolved physical regime and at fixed spatial side $L$ one establishes the uniform heat-trace estimate
$$
F_a(\beta)=A(L/\beta)^3[1+O(X^{-\eta})],\quad X=1+\log(L/\beta),\quad \eta>0,
$$
including nearby saddle temperatures, not just fixed dimensionless lattice temperature. The existing replica identity in [Physical counting corrections](counting_corrections.md) transfers the same power from an actual same-bare ratio with coefficient $(2-2^{-3})A$, if the cold trace is controlled uniformly.

Choose $t=(3AL^3/E)^{1/4}$, $v=AL^3 t^{-3}$, $X\asymp\log(LE)$. The upper count satisfies $\log N_a(E)\le F_a(t)+tE=(4+O(X^{-\eta}))v$. For lower use the tilted temperature $qt$ with $q=1+\kappa X^{-\eta/2}$, $\kappa$ fixed sufficiently large. Here $A>0$ and the estimate is uniform on a fixed relative neighborhood of $t$. The dimensionless Gibbs variable $Y=t(H_a-E_0)/v$ has
$$
v^{-1}\log\mathbb E_q e^{s vY}=(q-s)^{-3}-q^{-3}+O(X^{-\eta})
$$
uniformly for small $s$. Write $\delta=X^{-\eta/2}$. After subtracting $3q^{-4}s$, the right side is at most $C(s^2+\delta^2)$ uniformly for $q$ near one. With $s=\pm\delta$ the two Chernoff bounds give $\Pr_q(|Y-3q^{-4}|>B\delta)\le2e^{-cv\delta^2}$ for fixed $B>2C$. Choose $12\kappa>B$, so $3q^{-4}+B\delta<3$ eventually. The band lies below $E$ since $tE=3v$. Its Gibbs mass gives
$$
\log N_a(E)\ge F_a(qt)+qv(3q^{-4}-B\delta)+\log(1-2e^{-cv\delta^2})
=(4-O(\delta))v.
$$ No derivative of the pressure error is taken. Hence
$$
\log N_a(E)=4\,3^{-3/4} A^{1/4}(LE)^{3/4}[1+O((\log(LE))^{-\eta/2})].
$$
At fixed $\epsilon$, choose $p-p_\epsilon$ of order $X^{-\eta/2}$ in the coherent register lower bound. Its multiplicative dimension penalty is only a negative power of $X$, an additive logarithm negligible relative to the counting error. The same relative remainder transfers to the optimal register leading expression with $E/p_\epsilon$.

A calibrated free terminal reference in three spatial dimensions has $A=\pi^2[2(N^2-1)v_g^{-3}+(7/8)4N\sum_f v_f^{-3}]/90$, retaining the actual limiting gauge and fermion velocities. Actual interacting proof of the required uniform physical heat trace, especially at finite periodic odd $N$ with dynamical matter, remains the separate main obligation. A fixed-lattice or terminal dimensionless pressure does not establish that premise; no physical continuum memory or exact interacting subleading coefficient is claimed.
