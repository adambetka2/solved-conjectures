# Compact restoration in four sampled dimensions

**Analytical partial results, not Lean-verified.** For fixed $SU(N)$, $N\ge2$, consider the compatible finite weak-coupling horizon of [Compact normalization](compact_normalization.md). The arguments below concern its literal regular and marked compact coordinate programme. They repair finite-window selection, conditional restoration, latent histories and physical scale comparisons. They do not prove the uniform compact-history invariant needed for nonperturbative continuum renormalization.

## Symmetric normalized anchor law

Use the original centered all-shortest-contour map on unaffected regular faces. In a direct cleanup window of pitch $n$, draw independent anchors in the centered product cubes. Use a uniformly selected coordinate-run order for each root-to-anchor path and for each unoriented neighboring anchor pair; use its inverse on reversing orientation. Shared root paths cancel in a coarse plaquette. Define the sparse bad event at a plaquette as the union of fine marked-plaquette hits over the finite catalogue of all allowed route and sorting fillings and their reflected images. The catalogue has bounded cardinality independent of $n$. After the root paths cancel, each filling is a bounded number of coordinate-swap rectangles. A specified fine plaquette hit fixes two complementary anchor coordinates. Conditioning on the remaining independent coordinates gives probability at most $C/n^2$. A sparse cell with fewer than $cn$ marked plaquettes consequently has event probability at most $p=C/n$. Failed dense cells use their prescribed empty event and separate physical failure accounting.

For the bounded-degree dependency graph of these events, put $Z=\mathbb E\prod_v(1-1_{E_v})$. Expanding into connected event sets gives the hard-core polymer activity $(-1)^{|P|}\Pr(\bigcap_{v\in P}E_v)$. Coloring by $\Delta+1$ colors and applying Hölder bounds its modulus by $p^{|P|/(\Delta+1)}$. Connected set counts are exponential in their sizes; taking $n$ sufficiently large gives an absolutely convergent rooted log expansion with a spare exponential weight. Hence $Z>0$ and its normalized local insertions admit connected expansions. This is the usual cluster-expansion local-lemma estimate (see [Bissacot et al.](https://doi.org/10.1017/S0963548311000253)), applied to the actual anchor variables. The physical output kernel on a marked unoriented edge is the normalized Haar bump $k(P_e^{-1}B_e)$, with $k$ conjugation- and inversion-invariant. Integrating outputs first gives one. The anchor law, bad event catalogue and path laws transform by bijections under spatial signed permutations and time reversal. Thus this particular compact cleanup kernel is equivariant without a global random rotation.

The exact conditioned anchor law is locally stable under changes of sparse tests. Interpolate the bad-event factors by $(1-s)1_{E_v^0}+s1_{E_v^1}$ on the same product anchors, and insert a distinguished bounded test of anchor support $S$. A mixed derivative of the logarithm with respect to the test and $s$ contains only connected clusters from $S$ to a changed event. The differentiated event is bounded by the sum of its two original indicators, so the same coloring bound with factor two applies. Spending the spare graph exponent on the connecting path and the marked occurrence gives
$$
 |\mathbb E_1 F-\mathbb E_0 F|
 \le C\|F\|_\infty e^{Cq|S|}\sum_{v\in D}e^{-\mu\operatorname{dist}(v,S)},\qquad q=p^{1/(\Delta+1)},
$$
where $D$ is the actual set of changed tests. The estimate is on final event cells, not the fine microscopic hull. For a fixed output marginal integrate its bounded test against the normalized bumps first; a direct change in bump centers is a separate kernel difference. This estimate does not bound the signed original gauge measure.

A prospective bump can be integrated out only if no intervening branch decision has read its output. Conditional on the original raw prefix and selected anchors, the potential outputs are independent with the stated normalized bump densities. Reveal them only at their actual scheduled use; a nonanticipating skip integrates to one. Any output read before a failed branch remains in its actual source. No late failure redraws the original anchors or static wall shift.

## Exact restoration with long interactions

Use the actual separated whole-block inset domains of the direct $Q^k$ map: each unaffected face uses only its two block interiors and its exclusive crossing set. Enlarge the fixed wall gap to exceed twice the fixed short-row dependence radius. Thus disjoint successful inset domains have distinct active crossing variables, and a complete truncated short row intersecting one cannot intersect another. All original long interactions are still shared. A genuine held short stencil touching two prospective interiors cannot be released twice; keep its actual failed or joint branch.

Write the current positive row action using the genuine Hilbert-root amplitudes $W_r$. Truncate each amplitude before squaring, and keep the exact connected coefficients of
$$
 \|W_r\|^2-\|W_r^L\|^2
 =2\operatorname{Re}\langle W_r^L,W_r-W_r^L\rangle+\|W_r-W_r^L\|^2.
$$
Every term contains a long primitive. For the actual changed raw slots, ownership roots and frames $I_*$, the weighted row-graph estimate and Hilbert Cauchy–Schwarz give touched long norm at most $C|I_*|e^{-\nu L}$, provided the actual primitive incidence bound holds in the common chart. Unchanged exterior terms remain once. This bound uses current roots, not the number of microscopic descendants.

At fixed retained data $y$, let $x$ be the original selected short fibre, $x'$ the full ordinary dummy short fibre, $Z_s(y)>0$ the product of its genuine separated short normalizers including Haar/coarea, and $L_o,L_n$ the old and new touched long actions, respectively. Push the original marked integration forward into its actual retained latent variables, writing
$$
 J_y(dz)=\int e^{-wA_{o,s}(x,y)-wL_o(x,y,z)}f(x,y,z)\,d\mu_o(x,z).
$$
The exact insertion is
$$
 e^{-wA_{n,s}(x',y)-wL_n(x',y)}
 \left[e^{wL_n(x',y)}\frac{J_y(dz)}{Z_s(y)}\right]d\mu_n(x').
$$
Integrating the dummy gives $J_y(dz)$, since the two new long exponents cancel and the short fibre integrates to $Z_s(y)$. The unchanged exterior weight is still present exactly once. No interacting long-range denominator and no inverse of a signed coefficient is required. The inverse long factor in brackets is a genuine marked coefficient of the dummy variables; it cannot be discarded.

Both touched long exponents together cost at most $\exp(Cw|I_*|e^{-\nu L})$. A shared label stays one factor with its full original arguments; divide only its scalar charge between genuine accepted components whose changed entries it meets. An accepted old component of $r$ stamps has $|I_*|\le C_{\rm geom} r$ on its actual fixed inset geometry, and its existing retirement gate requires at least $\tau r$ distinct old credits to retire. Thus its additional cost per retired credit is at most $Cw C_{\rm geom}e^{-\nu L}/\tau$. No unrelated changed label is assigned to these credits. The omitted short positive shares retain their immutable original ownership IDs. Candidate gate counts precede every actual expiry; same-cell mergers can select the earliest birth and then minimum independent rank, an associative, equivariant selection with all latent old histories kept. Disjoint successful short integrations commute by exact Fubini with their common long factor, not by independent long normalization.

For this extra tail expense the fixed geometric hierarchy can be checked explicitly: put $u=1+\log(1/\delta)$, choose $L=u^b$, $b>1$, and the subsequent fixed wall and direct pitch scales as larger fixed powers of $u$. For the stated fixed-order chart constants $\exp(\operatorname{poly}(k))$, $k=O(\log u)$, and polynomial geometry factors, $\log C_{\rm geom}=o(u)$. The moderate threshold has $\log\delta_m^{-1}=u+o(u)$, so $C_{\rm geom}e^{-\nu L}/\delta_m^2\to0$. This particular charge fits any prescribed fraction of the existing retirement reserve. The later logarithmic real dependency radius $A\log w$ is not the fixed physical wall. Choose the weak threshold last.

## Latent kernels and actual current density

An old signed joint history $\mu(dx,dz)$ with absolute marginal dominated by $F(x)\,d\lambda(x)$ can be disintegrated as $d\lambda(x)K_x(dz)$ with $\|K_x\|_{\rm TV}\le F(x)$ almost everywhere. The old frame kernel need not have a density in $z$; a point mass at a function of $x$ is allowed. At a genuine regular/marked output branch, the current absolute marginal is dominated by the pushforward of $F\,d\lambda$ under the actual regular face constraints and bounded Haar kernels on the affected faces. The exclusive active inverses of the regular faces have invertible joint derivative at fixed other coordinates, so the pushforward there is absolutely continuous by change of variables, while the affected-face bumps have Haar densities. Fubini proves current Haar absolute continuity at each such actual finite step, even for an old singular frame kernel. This does not give a density bound uniform in the number of steps. A genuine invalid current active chart must still follow its true marked/failure branch. Old frame constraints on the already integrated original configuration are not reimposed on a dummy.

Normalized density derivatives and finite Peter–Weyl projection work for measure-valued coefficients in total variation: pair with bounded latent tests, transfer derivatives or the dual-closed PW projector to the actual independent-coordinate density, and take the supremum over those tests. A test depending on the integrated raw variable must first be included in the old source. The old physically held slot is never projected prematurely.

For a new compensator vertex genuinely analytic on the ordinary tube, its absolute marked graph norm is controlled by the product exponential expansion: if $b_\gamma$ are the strong weighted analytic norms, the sum of all marked products is at most $\exp(w\sum_\gamma b_\gamma)$, paid once by the preceding long-row reserve. It creates no new arbitrary real rank. Mixed canonical transported curvature pairs whose rough dependence is only through real old unitary transport matrices can remain holomorphic in the regular dummy arguments; a word of $m$ regular occurrences on imaginary tube $\rho$ has norm and inverse norm at most $e^{C\rho m}$. Use actual canonical path lengths dominated by hull length and the reflected holomorphic adjoint. For a certified finite near mixed family, choose legal active leaves outside the arbitrary real support and the dummy arguments of the mixed words, which ensures a fixed independent chart; only the real support is counted in the PW rank. Project the whole bounded mixed old source in those real variables. Genuine mixed physical guards and failed uniform complex charts remain real. The uniform density shift bounds and actual whole-history support are still required for maturation.

## Common-origin paired comparison

Two singular old-frame kernels need not be close in total variation: on normalized circle Haar, $dx\,\delta_x(dz)$ and $dx\,\delta_{x+\epsilon}(dz)$ have equal current marginals but TV difference $2$ for nonzero $\epsilon$. At a genuinely matched post-stop branch compare the original raw carrier before either latent pushforward. For weights $a_b$ and actual downstream tests $G_b\circ\phi_b$, the difference is
$$
 \int(a_1-a_0)G_0(\phi_0)\,d\nu+\int a_1[G_1(\phi_1)-G_0(\phi_0)]\,d\nu .
$$
The fixed physical $Q$ map and raw guard programme give the same original recorded frame arguments in a matched chart, independent of the stationary reference. Moving annulus selectors and long compensation weights are compared on these original arguments, not by differentiating an arbitrary bounded old factor. A genuinely altered readout requires a specific comparison (a unitary-word telescoping bound, or a quantitative original-envelope boundary-band bound for a moving threshold) or a genuine unmatched history tag. The new marginal absolute-continuity result cannot supply that comparison on its own.

## Moving physical-temperature stop

For a fixed spatial physical volume $V$ and inverse physical temperature $\beta$, use the same original bare trajectory for $\beta$ and $2\beta$. Stop at $a_*$ with $T_*=\beta/a_*\asymp(1+\log W_*)^A$, $W_*=1+\log(1/a_*)$, by rounding a compatible mesh. IF the actual first-wrap history envelope of the compact induction holds with intensity $Cw^P\exp[-c\beta/(a(1+\log w)^B)]$ per spacetime root, its early contribution divided by $V\beta^{-3}$ has bound
$$
 C\sum_{k\ge0}(T_*M^k)^4(W_*+k)^P
 \exp\left[-\frac{cT_*M^k}{(1+\log(W_*+k))^B}\right]
 \le C' W_*^P T_*^4 e^{-c'T_* /(1+\log W_*)^B}.
$$
The inequality follows by bounding the logarithmic denominator by $C(1+\log W_*)^BM^{k/2}$ and summing the remaining superexponential tail. For $A>B+1$ this is smaller than every inverse power of $W_*$, uniformly over finer microscopic horizons. The exact free gauge quotient has two physical transverse polarizations; the root-tree Haar Jacobian cancels the third Euclidean transverse determinant. The calibrated free thermal coefficient is $(N^2-1)\pi^2/(45v^3)$. Common bulk scalar cancellation in the two replicas and actual terminal upper/lower bounds would therefore yield the physical coefficient, as in [Physical counting corrections](counting_corrections.md). The moving-stop estimate does not establish those actual inputs or identify the interacting continuum spectrum.

## Remaining proof obligation

The finite-step identities above do not establish an invariant uniformly preserved through arbitrarily many actual compact refinements, including every true failed and mismatched branch. This is the remaining normalization gate. In particular the actual joint rooted source bounds and physical lifetime estimate must hold simultaneously for the full selected geometry and maturation programme; they cannot be assumed from scalar stability or absolute continuity. The same-bare continuum pressure and coupled critical gauge–fermion elimination then still require verification. No continuum or physical memory theorem is claimed here.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
