# Physical counting corrections

**Conditional analytical implication, not a continuum pressure result.** The trace ratios below must hold uniformly for the actual same-bare Hamiltonian along physical refinement, in the same sector at every temperature. Terminal dimensionless free pressure, or taking the energy to grow with the UV cutoff, is not that input.

[`replica_inversion` and `replica_transfer`](../lean/Digitization/Capacity/ReplicaTrace.lean) cover the sequence argument for the leading pressure coefficient. Take $q_{n,j}=\beta_n^d q_{a_n}(2^j\beta_n)$ with nonnegative, nonincreasing rows. If $2q_{n,j}-q_{n,j+1}\to C_0(2^{-d})^j$ for each fixed $j$, the conclusion is $q_{n,0}\to C_0/(2-2^{-d})$. Indeed $0\le 2q_{n,j}-q_{n,j+1}\le 2q_{n,0}\le 2(2q_{n,0}-q_{n,1})$, so the weighted series admits a common summable majorant for all sufficiently large $n$. The parameter in `ReplicaTransfer` is $2^{-d}$. The geometric ratio after weighting is $2^{-(d+1)}$. Run `sh scripts/verify.sh coherent-capacity` to replay the [audit](../lean/Digitization/Capacity/Audit.lean). The actual heat-trace hypotheses, passage to hard counts and subleading corrections require separate proofs.

Put $q_a(\beta)=\log\operatorname{Tr}\exp[-\beta(H_a-E_0(a))]$, $R_a(\beta)=2\log Z_a(\beta)-\log Z_a(2\beta)$. Then
$$ q_a(\beta)=\sum_{j\ge0}2^{-j-1}R_a(2^j\beta). $$
The remainder is $2^{-J}q_a(2^J\beta)$ and vanishes by nonnegativity and monotonicity. A bound for $R_a(\beta_0)$ controls the cold tail since $q_a(\beta_0)\le R_a(\beta_0)$. Thus from a cutoff-uniform resolved $R_a(\beta)\sim C_0\beta^{-d}$ through fixed $\beta_0$ one gets $q_a(\beta)\sim A\beta^{-d}$, $A=C_0/(2-2^{-d})$. For the hard count, the upper bound is $\log N_a(E)\le\beta E+q_a(\beta)$. For the lower, tilt to canonical model energy $(1-\delta)E$ and apply exponential Markov at temperatures $(1\pm h)\beta$ with fixed $h$ small relative to $\delta$. Expanding $(1\pm h)^{-d}$ shows Gibbs mass $1-o(1)$ in a band of width $O(\delta E)$ below $E$. Count this mass with the lower band endpoint, and first take large resolved energy then $\delta\downarrow0$. This gives
$$
 \log N_a(E)\sim(d+1)d^{-d/(d+1)} A^{1/(d+1)} E^{d/(d+1)} .
$$
For $d=3$ the coefficient is $4\cdot3^{-3/4}(8C_0/15)^{1/4}$, retaining physical volume in $C_0$. The high-energy coefficient is not a vacuum preparation or efficient gate theorem.

Suppose further the actual resolved replica expansion has the form (symbolic coefficients, not claimed QCD values)
$$
 R_a(\beta)=\beta^{-d}\left[C_0+\frac{C_1}{\ell}
 +\frac{C_{3/2}}{\ell^{3/2}}
 +\frac{C_{2,\log}\log\ell+C_2}{\ell^2}
 +o(\ell^{-2})\right],\qquad \ell=\log(1/(\Lambda\beta)).
$$
Put $r=2^{-(d+1)}$, $\alpha_1=C_1/C_0$, $\alpha_{3/2}=C_{3/2}/C_0$, $b_{\log}=C_{2,\log}/C_0$, $b=C_2/C_0+\alpha_1(\log 2)r/(1-r)$. Exact dyadic inversion gives the same bracket relative to $A\beta^{-d}$ with these normalized coefficients. Indeed expand $(\ell-j\log 2)^{-1}$ and sum the geometric first moment $r/(1-r)$; the other shifted terms contribute beyond $\ell^{-2}$. Large $j$ are negligible using the uniform resolved pressure bound and the cold bound. All temperatures at the saddle and its fixed multiples must be admitted by the same cutoff regime.

Let $\beta_*=(dA/E)^{1/(d+1)}$, $S=A\beta_*^{-d}$, $\ell_*=\log(1/(\Lambda\beta_*))$. The model Legendre minimum equals
$$ S\left[(d+1)+\frac{\alpha_1}{\ell_*}
 +\frac{\alpha_{3/2}}{\ell_*^{3/2}}
 +\frac{b_{\log}\log\ell_*+b-d\alpha_1^2/(2(d+1))}{\ell_*^2}
 +o(\ell_*^{-2})\right].$$
Indeed put $y=\beta/\beta_*$ in $\beta E+q$, divided by $S$. The model minimizer is $y=1+\alpha_1/((d+1)\ell_*)+O(\ell_*^{-3/2})$. Expanding $dy+y^{-d}$ and the first inverse-log term gives the displayed negative second-order saddle shift. Uniform pressure approximation on a fixed multiple saddle window transfers through the infimum without differentiating its remainder.

To transfer this **correction precision** to a hard count rather than merely the Legendre minimum, one sufficient extra requirement is the actual Gibbs variance $q_a''(\beta)\le C\beta^{-d-2}$ near the saddle. Tilt to mean $(1-2\delta)E$ with $\delta=\beta_*^{d/4}$; convexity and the leading expansion bracket the tilt within fixed saddle multiples. Chebyshev supplies mass $1-O(\delta^{-2}\beta_*^d)$ in $[(1-3\delta)E,(1-\delta)E]$. The count loses at most $O(S\delta+1)=o(S/\ell_*^2)$ relative to the Legendre minimum. A uniform zero-free complex log branch on a disk of radius $c\beta$, bounded by $C\beta^{-d}$, supplies the variance bound by Cauchy. Real positivity alone does not give that disk. Alternatively a stronger real pressure remainder $o(\ell^{-4})$ with smooth explicit model through that order allows shrinking-window exponential Markov ($h\asymp\delta=o(\ell^{-2})$, but pressure error $o(\delta^2)$). None of these actual interacting variance or higher-order pressure inputs is supplied by the regular recurrence alone.
