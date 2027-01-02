# Connections between proofs

29 December 2026 · Research notes · The sketches below are distinct from the linked Lean proofs.

## Flat tori

The [Lean result](../../../conjectures/partial/clifford-torus/PROOF.md) now gives smooth openness at the fixed cone immersion on the whole torus. The analytic embedding question at the standard torus remains open.

The [three-torus candidate](../../../conjectures/partial/clifford-torus/docs/torus_perturbation.md) combines the jet calculation in the local embedding project, the Taylor contraction result from Gromov 42 and the compact perturbation theorem. It addresses the question after Gromov 4 about perturbing the standard torus in seven dimensions.

## Cutoff through a graph cover

The [Lean proof](../../../conjectures/partial/cover-entropy/PROOF.md) now establishes the equivalence below and its Frobenius sufficient condition. The proof uses a coupling with cost $\log(d/(d-1))$ and a clipped logarithm for the converse. The following text retains the original heuristic derivation.

[Peres's conjecture](https://arxiv.org/pdf/2307.10066#page=6) asks for total variation cutoff for rate-one simple walk on every growing sequence of connected vertex-transitive graphs with bounded degrees and uniformly positive spectral gaps. The [local project](../../../conjectures/partial/vertex-transitive-expander-cutoff/PROOF.md) controls weakly symmetric graphs. A cover may lose that symmetry. The following candidate asks how much information about the sheet of a cover is still missing at one nonbacktracking length.

**Sources.** The radial walk and cover comparison are from [Cinna Davis's project, Gaussian profiles and growing graph covers](https://github.com/1337isnot1337/solved-conjectures/blob/15456dc27db7e2343a03c97b135cf296998f5cb8/results/transitive-expander-cutoff/radial-profiles.md). See also [Wentao Li's path counts and subpolynomial sheet bound](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/main/problems/485/notes/working-note.md) and [entropy criterion](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/expander-cutoff/paper.md). The calculation below is a proposed relative entropy formulation. No priority claim is made.

Let $G\to H$ be connected simple $d$-regular covers with fixed $d\ge3$, $N=|G|\to\infty$, $M=|H|$, $G$ vertex-transitive with uniform positive gap. Set $q=d-1$, $v=(d-2)/d$ and $L=\log N$. Suppose $H$ has worst-case cutoff at $T_H$, or mixes at every fixed accuracy in $o(L)$ time, in which case put $T_H=0$. Define

$$
T=\max\{v^{-1}\log_q N,T_H\},\qquad r_*=\lceil vT\rceil.
$$

From a uniform starting vertex $x$, take the nonbacktracking endpoint law $p_{x,r}$ **conditional on the start**. Write $w_{x,r}$ for the uniform lift of its projection to $H$. Consider

$$
D_r=\mathbb E_x D_{\rm KL}(p_{x,r}\Vert w_{x,r})
=\log(N/M)-H(X_r\mid \pi X_r,X_0).
$$

**Candidate equivalence.** Cutoff upstairs at this particular $T$ holds if and only if $D_{r_*}=o(L)$. This allows polynomially large fibres. Its failure only rules out this mixing location.

### Derivation

Use the analogous divergence on the last oriented edge. Projecting to its head loses at most $\log d$ by the entropy chain rule. Uniform lifting commutes with the edge transition by unique path lifting. Data processing therefore gives $`D_r\le D_{r_*}+\log d`$ for all $`r\ge r_*`$. The [local KL lemma](../../../conjectures/partial/vertex-transitive-expander-cutoff/lean/ExpanderCutoff/Parabolic.lean#L190) assumes strictly positive laws. Here add the same small uniform component to both edge laws, apply the lemma and take the limit. The edge transition preserves uniformity and the upstairs law is supported where the lifted law is positive.

At $t=(1+\epsilon)T$ the simple walk is the mixture over the distance $R_t$ of the rate-one tree walk. Positive radial drift gives $\Pr(R_t\lt r_*)=o(1)$. Every conditional divergence is at most $\log(N/M)$. Joint convexity consequently gives $o(L)$ for the divergence of the heat law from the uniform lift of its projection, averaged over starts. The projected heat law is $o(1)$ from uniform in total variation, so its entropy deficit is $o(L)$ by the coupling bound $h_2(\delta)+\delta\log M$ at distance $\delta$. Adding gives $o(L)$ for the upstairs deficit. Transitivity makes it identical at all starts.

For any probability law $p$ on $N$ vertices with deficit $D$, the mass where $Np>e^b$ is at most $(D+1/e)/b$ since the negative part of the mean log density is at most $1/e$. Choose $b=\sqrt{(D+1)L}$. Discard that mass and run the walk another $b/\gamma$ units at gap $\gamma$. The retained density has $L^2$ norm at most $e^{b/2}$ and contracts to its mean with error at most $e^{-b/2}$. The extra time is $o(L)$. Before $(1-\epsilon)T$, either projection to the base or the tree ball bound gives distance tending to one.

Conversely, cutoff at $T$ gives heat entropy $L-o(L)$ at $(1+\epsilon)T$. The mixing entropy of the radius is $O(\log(2+t))$, by comparison with the geometric law of the same mean. For $`r\ge r_*`$ the entropy of an endpoint after $r$ steps is at most the entropy at $`r_*`$ plus $`\log d+(r-r_*)\log q`$ by recording the remaining path. Shorter radii have probability $o(1)$. The mean absolute deviation of $R_t$ from $vt$ is $O(\sqrt t+1)$ by the biased Poisson difference coupling and the finite expected number of visits to zero. Since $T=O(L)$, the entropy at $`r_*`$ is at least $L-O(\epsilon L)-o(L)$. Let $\epsilon$ decrease to zero. The conditional divergence is bounded by the total deficit, as required.

### Where the two external repositories enter

For each new adjacency eigenvalue $\lambda$ on the complement of the lifted base, normalize by $a=\lambda/\sqrt q$. Take parameters $\alpha,\alpha^{-1}$ with sum $a$. The rank-two specialization of [constantterm's Hermite form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Ramanujan/GramIntersectionMatrix/HermiteSchurForm.lean) on indices $0,1$ is

$$
\begin{pmatrix}2&a\\a&2\end{pmatrix}.
$$

It is positive semidefinite exactly in the tree band. Put $\theta_\lambda=\mathop{\mathrm{arcosh}}(\max(1,|a|/2))$. The larger nonbacktracking root modulus is $\beta_\lambda=q^{-1/2}e^{\theta_\lambda}$. The Davis project bounds the squared Frobenius norm of the length-$`r`$ nonbacktracking kernel minus its fibre average by $C_d(r+1)^2\sum_{\rm new}\beta_\lambda^{2r}$, counting multiplicities.

This directly controls the entropy test. For one start write $p=p_{x,r}, w=w_{x,r}$ and $U$ for the upstairs uniform law. For $s>0$ split the logarithm at $w+sU$. Jensen and cancellation of $p-w$ in each fibre give

$$
D_{\rm KL}(p\Vert w)
\le \log\left(1+N\|p-w\|_2^2/s\right)+\log(1+s).
$$

Indeed the first term uses $\sum p^2/(w+sU)$ after the cross term vanishes. The second uses that $\log(1+sU/w)$ is constant on occupied fibres. Thus its expectation under $p$ equals that under $w$, bounded by $\log(1+s)$ by Jensen. Average and optimize $s$ to obtain $`D_r\le2\log(1+\|B_r(I-\Pi)\|_F)`$ with $B_r$ the vertex kernel and $\Pi$ the uniform fibre projection.

Thus a subpolynomial sum of $`\beta_\lambda^{2r_*}`$ suffices. If every new mode is in the band, the sum is at most $`N q^{-r_*}\le1`$. Even $N^{o(1)}$ exceptional modes cost at most one each. Testing at the later base scale can discount additional outliers. [Our weak symmetry bound](../../../conjectures/partial/vertex-transitive-expander-cutoff/lean/ExpanderCutoff/LeftRight.lean#L1204) and Salez's criterion can supply the base cutoff.

The [Hecke bound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22867-L22888) has the same $2\sqrt q$ at rank two and index one. Its [result entry](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L127-L131) concerns automorphic forms. To apply it one would have to identify the new adjacency modes with the specified spherical cuspidal eigenfunctions with matching normalization, treating any exceptions separately. The calculation above requires no automorphic theorem. Arbitrary transitive expanders need not come equipped with a helpful quotient or such a description of their spectrum.

## Two overlaps that leave the central issue unresolved

* **Conway 99.** [The crossing estimate](https://github.com/1337isnot1337/solved-conjectures/blob/15456dc27db7e2343a03c97b135cf296998f5cb8/docs/conway-99-crossings/README.md) gives $P\le978$. [Our prism bound](../../../conway-99/lean/Conway99/GridTrade.lean#L115-L128) gives $P\le849$ and its three inequalities admit numerical witnesses even at $P=0$. The [ordered-edge transport result](https://github.com/1337isnot1337/solved-conjectures/blob/15456dc27db7e2343a03c97b135cf296998f5cb8/results/conway-99-transport/README.md) addresses commuting matrices. Our [transfer dimension bound](../../../conway-99/docs/transfer_dimension.md) bounds ranks. A rank lower bound does not produce a nontrivial commuting matrix.
* **Frankl.** [The path occupancy argument](https://github.com/1337isnot1337/solved-conjectures/blob/15456dc27db7e2343a03c97b135cf296998f5cb8/results/frankl-conditional-path-occupancy/PROOF.md) fixes the same rare vertices across every feasible exterior trace. That uniform choice is useful for the [local fibre analysis](../../../conjectures/partial/frankl-union-closed/PROOF.md#remaining-implication). The argument requires a long induced path with degree-two internal vertices. The [two-family criterion](../../../conjectures/partial/frankl-union-closed/docs/union_inequalities.md#equivalence-with-a-two-family-inequality) imposes average frequency bounds across an arbitrary list. It supplies neither this path nor a single common witness across trace classes.
