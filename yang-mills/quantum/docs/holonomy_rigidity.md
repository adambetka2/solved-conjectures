# Approximate holonomy rigidity

**Paper-level diagnostic.** This note describes a possible algebraic ingredient for coarse-graining and two limitations of that ingredient. It is not a vacuum statistic or an interacting continuum theorem.

Let $G$ be a fixed compact Lie group with invariant metric Lie algebra $\mathfrak g$ and bracket bound $\|[x,y]\|\le b_{\mathfrak g}\|x\|\|y\|$. Let $U_i$ be block holonomies based at the same vertex. Define $D_i=\operatorname{Ad}(U_i)-I$ and $C=\sum_i D_i^*D_i$. Let $P$ project onto the eigenvalues of $C$ at most $\lambda$, and suppose the complementary spectrum is at least $\Lambda>0$. Then
$$\|(I-P)[Px,Py]\|\le 2 b_{\mathfrak g}\sqrt{\lambda/\Lambda}\|x\|\|y\|.$$
Indeed $D_i[x,y]=[D_ix,\operatorname{Ad}(U_i)y]+[x,D_iy]$. For $x,y$ in the low space, take the $\ell^2$ norm over $i$ and use the form bound of $C$ on $P$. The complementary form of $C$ is at least $\Lambda$, giving the inequality.

In the vicinity of an exact centerless compact subalgebra, classical rigidity supplies quantitative rounding. In a graph chart $T:\mathfrak h\to\mathfrak h^\perp$, the closure defect is $(I-P_{\mathfrak h})[x+Tx,y+Ty]-T P_{\mathfrak h}[x+Tx,y+Ty]$. Its derivative is the Chevalley–Eilenberg differential on 1-cochains with values in $\mathfrak g/\mathfrak h$; Whitehead's first lemma identifies the kernel with the tangent to the conjugacy orbit. On a transverse slice its least singular value is positive, so Taylor expansion gives a local linear distance bound. Compactness gives a uniform constant for exact centerless subalgebras of fixed rank in fixed ambient compact algebra, using the finite conjugacy orbit cover or a positive centerlessness bound. This is a classical rigidity consequence, not a new unconditional theorem for all approximate subalgebras. The [linked compact-group library](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Lie/CompactGroups/Structure/Proof/Rigidity.lean) is used as established input in its stated scope, following Adam's instruction, without independent replay.

## Weak coupling is not alignment

In SU(2), view $U_i$ as a unit quaternion $(s_i,v_i)$, with adjoint rotation axis $n_i=v_i/|v_i|$ and weight $w_i=4|v_i|^2$ (zero terms omitted). Exactly
$$C=W I-\sum_i w_i n_i n_i^{\mathsf T},\qquad W=\sum_i w_i.$$
The second eigenvalue is at least $W/2$, and the first divided by $W$ is the minimum weighted mean squared sine of angles to a common axis. Project each quaternion onto the unit circle in $\operatorname{span}(1,n)$: its squared Frobenius distance to that circle is $4(1-\sqrt{1-u})$ with $u=|v_i-(v_i\cdot n)n|^2$, between $2u$ and $4u$. Minimizing the sum over $n$ gives total squared distance to a common torus between $c_1/2$ and $c_1$, where $c_1$ is the smallest eigenvalue of $C$. Two equally weak perpendicular rotations have eigenvalues $(w,w,2w)$; making the coupling small gives no separated one-dimensional mode. More generally if $U_i=\exp(gX_i)$ with $|g\omega|\le\eta\le1$ for every eigenvalue $i\omega$ of $\operatorname{ad} X_i$, the scalar sine formula gives
$$(1-\eta^2/12)\sum_i(\operatorname{ad}X_i)^*\operatorname{ad}X_i
\le g^{-2}C\le\sum_i(\operatorname{ad}X_i)^*\operatorname{ad}X_i.$$
This is an exact relative form comparison after summing; directions of normalized logarithms, not scalar weakness, govern spectral ratios.

## Singular centers prevent unconditional linear rounding

In $\mathfrak{su}(4)$ take two independent diagonal traceless $H_i$ whose first two diagonal entries agree, and two elements $X_i$ of the top-left $\mathfrak{su}(2)$ with nonzero bracket. The orthogonal projection onto $\operatorname{span}(H_i+\varepsilon X_i)_{i=1,2}$ has closure defect $\Theta(\varepsilon^2)$: the bracket is $\varepsilon^2[X_1,X_2]$, with nonzero limiting normal component. Its distance in projection norm to any two-dimensional compact Lie subalgebra is nevertheless $\Omega(\varepsilon)$ (and the unperturbed plane gives an $O(\varepsilon)$ upper bound). Otherwise projecting the generators onto exact planes at distance $o(\varepsilon)$ would produce commuting vectors $H_i+\varepsilon X_i+o(\varepsilon)$ since all compact two-dimensional Lie algebras are abelian. Project their bracket onto the top-left $\mathfrak{su}(2)$: terms with a bracket with $H_i$ vanish by invariance of the inner product and $[H_i,\mathfrak{su}(2)]=0$, leaving $\varepsilon^2[X_1,X_2]+o(\varepsilon^2)$, a contradiction. This does not exclude centerless rigidity or a theorem for special holonomy spectral subspaces.

## Analytic product control

The [quantitative BCH remainder bounds](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Algebra/CampbellHausdorff/Bounds.lean) give a scalar majorant that also controls multiple factors. For a submultiplicative norm and $S=\sum_j\|X_j\|\le\rho<\log 2$, absolute homogeneous coefficients of $\log(\prod_j\exp(tX_j))$ are majorized by those of $-\log(2-\exp(tS))$: first majorize the product minus identity by $\exp(tS)-1$, then use the absolute logarithm series. Rescaling to $tS=\rho$ bounds the degree-$k$ and higher remainder at $t=1$ by $(S/\rho)^k[-\log(2-e^\rho)]$. The estimate does not add a separate multiplicative error per link. The small total logarithm hypothesis is not itself uniform for a fixed physical contour under lattice refinement.

These deterministic estimates suggest a quantitative diagnostic of a gauge-block symmetry split. A relevant alignment/nondegeneracy law in the actual vacuum, and an approximation preserving non-Abelian dynamics under any such split, remain to be proved. They neither justify commuting approximants nor prove any new Langlands result.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the estimates and examples. No new Lean target or novelty of classical Lie rigidity is claimed.

### References

- R. W. Richardson, [A rigidity theorem for subalgebras of Lie and associative algebras](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-11/issue-1/A-rigidity-theorem-for-subalgebras-of-Lie-and-associative-algebras/10.1215/ijm/1256054787.pdf), Illinois J. Math. 11 (1967).
- [constantterm/gln, exact revision](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).
