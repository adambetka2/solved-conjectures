# Ground-relative dressed reduction

**Paper-level general operator theorem.** This is an analytical tool for coarse Hamiltonian construction, not yet a realization in the interacting continuum gauge vacuum. The Schur complement and rational subspace methods are established techniques. The statement below gives explicit full-window errors for a static Hermitian realization without small off-diagonal coupling.

## First-order dressing

Let $A\ge0$ be a finite-dimensional Hermitian operator, or a bounded nonnegative selfadjoint operator, with orthogonal decomposition $P+Q=I$. Write its blocks as
$$A=\begin{pmatrix}A_{PP}&V\\ V^*&D\end{pmatrix},\qquad D\ge\Delta I_Q,\quad \Delta>0.$$
Let $\Pi=\mathbf1_{[0,E]}(A)$, $0<E<\Delta$, and $A_w=A|_{\Pi}$. Define $K=D^{-1}V^*$, $L=(I,-K)^{\mathsf T}$ on $P$, $M=I+K^*K$, $J=LM^{-1/2}$, and
$$A_{\rm eff}=M^{-1/2}(A_{PP}-VD^{-1}V^*)M^{-1/2}.$$
Then $J$ is isometric, $A_{\rm eff}=J^*AJ\ge0$, and
$$\|J e^{-itA_{\rm eff}}J^*\Pi-e^{-itA}\Pi\|\le (2+|t|E)E/\Delta.$$
There is no bound required on $V/\Delta$. All zero-energy states are exactly retained: $A\psi=0$ implies $\psi=LP\psi$, and $A_{\rm eff}u=0$ implies $AJu=0$ by nonnegativity.

**Proof.** The $Q$ part of $A\Pi=\Pi A_w$ gives
$$Q\Pi+KP\Pi=D^{-1}Q\Pi A_w=:R,\qquad \|R\|\le E/\Delta.$$
Set $F=M^{1/2}P\Pi$. Then $JF=\Pi-R$, and $J^*\Pi=F-M^{-1/2}K^*R$, so $\|J^*\Pi-F\|\le E/\Delta$. Since $J^*A=(M^{-1/2}(A_{PP}-VD^{-1}V^*),0)$, we have $A_{\rm eff}F=J^*\Pi A_w$. Hence the intertwining defect of $F$ is at most $E^2/\Delta$. Apply Duhamel to $e^{-itA_{\rm eff}}F-F e^{-itA_w}$, use $\|JF-\Pi\|\le E/\Delta$ and replace $F$ by $J^*\Pi$. This proves the claimed bound. Compress a bounded readout $O$ as $J^*OJ$ and track lost probability by an erasure flag; the expectation error is bounded by twice the state-norm error times $\|O\|$.

## Arbitrary-order rational dressing

Suppose $P$ has finite rank. For integer $m\ge1$ put
$$\mathcal V_m=P\mathcal H+\sum_{j=1}^m D^{-j}V^*P\mathcal H,\qquad
\dim\mathcal V_m\le(m+1)\operatorname{rank}P.$$
Let $P_m$ be its orthogonal projection and $A_m=P_m A P_m$ restricted to $\mathcal V_m$. When the operators are embedded back into the original space,
$$\|e^{-itA_m}P_m\Pi-e^{-itA}\Pi\|\le C(1+|t|E)(E/\Delta)^{m-1/2}.$$
The exact vacuum subspace is contained in $\mathcal V_m$.

**Proof.** Iterating the same $Q$ equation gives
$$Q\Pi=-\sum_{j=1}^m D^{-j}V^*P\Pi A_w^{j-1}+R_m,\quad R_m=D^{-m}Q\Pi A_w^m.$$
The vector map $\Pi-R_m$ has range in $\mathcal V_m$, with $\|R_m\|\le(E/\Delta)^m$ and $\|A^{1/2}R_m\|\le \Delta^{1/2-m} E^m$ (the latter uses $R_m\in Q$ and the spectral calculus of $D$). The Galerkin map
$$G_m=(A_m+E)^{-1}P_m\Pi(A_w+E)$$
is the best approximation in the $A+E$ form norm, since it solves the projected normal equations. Hence
$$\|\Pi-G_m\|\le \frac{\|(A+E)^{1/2}R_m\|}{\sqrt E}\le\sqrt2(E/\Delta)^{m-1/2}.$$
The exact residual is $A_m G_m-G_m A_w=(P_m\Pi-G_m)(A_w+E)$. Its norm is at most $2E\sqrt2(E/\Delta)^{m-1/2}$ since $G_m$ is in $\mathcal V_m$. Applying Duhamel and replacing $G_m$ by $P_m\Pi$ proves the assertion. If $A_w=0$ on a vector, $R_m$ vanishes there, so it lies in $\mathcal V_m$. These estimates hold for the full input window and do not require individual eigenvector matching.

## Limitations for gauge digitization

The hypothesis is the ground-relative complement bound for the **coupled** operator, independently chosen coarse projection $P$, not just a local excitation gap of an isolated block. The [frozen-fiber obstruction](fiber_separation.md#obstruction-to-bare-global-frozen-projection) gives a counterexample to identifying these two bounds. In an unbounded problem one can use finite caps and their convergence, or establish closed-form versions of each block identity; the theorem above does not automatically assert the latter. One must construct the coarse projection and compute the dressed bases, metric and compressed observables without access to the unknown exact vacuum. If such a sequence has quantitative separation at successive UV scales, uniform window errors telescope under the isometric maps; the displayed geometric decay in $E/\Delta$ makes a geometric UV sequence attractive. Neither a proof of that physical separation nor an algorithm for the resulting vacuum data is given here.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) derived the stated operator estimates. No Lean target or novelty of the underlying Schur complement is claimed.

### References

- S. Bravyi, D. DiVincenzo and D. Loss, [Schrieffer–Wolff transformation for quantum many-body systems](https://arxiv.org/abs/1105.0675), Ann. Phys. 326 (2011).
