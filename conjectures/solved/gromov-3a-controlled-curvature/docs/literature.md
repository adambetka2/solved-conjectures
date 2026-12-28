# Controlled curvature in the literature

The references below were checked on 28 December 2026. A result recorded as a statement in a paper is not a Lean hypothesis here.

## Gromov's approximation results

[Gromov, *Isometric Immersions with Controlled Curvatures*, JAMR 1 (2023)](https://jamathr.org/index.php/jamr/article/download/Vol-1Issue-1Paper-1/6455/21699) and [arXiv:2212.06122](https://arxiv.org/abs/2212.06122) use $s_m=m(m+1)/2$. The following distinguishes the dimension of $X$, an auxiliary immersion dimension $n$, the dimension $M$ of the target, and the number of circle factors.

| Passage | Scope reported in the paper | Relevance to §3.A |
| --- | --- | --- |
| §§1.E–G, pp. 4–6 | Torus compression, local compression under curvature and injectivity radius assumptions, and metric addition using independent normal fields along the input map. | The rescaled inverse operators in the compression argument need derivative bounds uniform in the frequency. |
| §1.H, p. 6 | For compact $X^m$ admitting a smooth immersion to $\mathbb R^n$ and $M\ge s_n+n+1$, a sequence of isometric approximations at distances at most $1/i$ with curvature bounded by $i C_m+o(i)$. | This is the corollary as stated. Applying the preceding metric-addition lemma requires its normal-field hypotheses. No proof of the general corollary is imported here. |
| §1.I, pp. 6–7 | Flat torus, compact target, image away from its boundary, trivial pullback tangent bundle, $M\ge s_m+m+1$. | The approximants may induce a scalar multiple of the requested metric. |
| §§2.A–B, pp. 8–9 | Invariant Clifford subtori and an $m$-free bending construction with positive tolerance. The genericity check in §2.B is left to the reader. | The exact closed-subtorus reading of §2.A fails at $(2,53)$. The proof does not rule out bending at positive tolerance. |
| §2.C, p. 9 and footnote 15 | For $X^m$ compact immersible in $\mathbb R^n$ and $M>s_m+m(n-m)+2n$, the sequence coefficient is $b_n+\Delta(n,\lfloor M/2\rfloor)$, where $b_n=\sqrt{3n/(n+2)}$. Equality in the dimension bound is allowed when its right side is even. | The auxiliary dimension and the half-dimension argument both matter. The bound is different from $b_m+\Delta(m,M)$. |
| §2.D, p. 10 | The square of normal curvature is evaluated on unit vectors via the second fundamental form. | This is the normalization in [CurvatureLE](../lean/ControlledCurvature/Statement.lean). |
| §3.D, p. 13 | Parametric approximation along a line field with a bundle injection, stated without proof. | It prescribes the metric on one direction. |

[ReciprocalRadii.lean](../lean/ControlledCurvature/ReciprocalRadii.lean) proves that bounds of the sequence form used in §§1.H and 2.C give the all-radii formulation at exactly the same coefficient. The existence and uniform estimates in those corollaries are separate analytic questions.

## Curvature, rational planes and equality

* [Gromov, *Curvature, Expansion, Kolmogorov’s Diameter, Hilbert’s Rational Designs and Overtwisted Immersions I*, §§2.1 and 3.B](https://arxiv.org/pdf/2210.13256#page=13) studies the fourth-moment problem for real subspaces. In dimension two the squared optimal value is $3/2$ for $N\ge3$. The conversion to an invariant closed subtorus calls for a rational plane. Clearing denominators of rational weights by repetitions controls particular cardinalities and their multiples.
* [Gromov, *Lectures on Immersions with Controlled Curvatures*, §§2.A and 13](https://arxiv.org/pdf/2511.01796) treats a real-plane construction and closed subtori at positive tolerance separately. The [prime obstruction](../lean/ControlledCurvature/CliffordPlanes.lean) concerns exact closed attainment for a specified number of factors.
* [Petrunin, *Gromov’s tori are optimal*, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2304.00886) proves the lower bound $b_m$ in the unit ball for all immersed $m$-tori, with average bounds for flat tori. [TorusBound.lean](../lean/ControlledCurvature/TorusBound.lean) uses flatness and exactly two normal directions to obtain $\sqrt2$ for the square flat two-torus in four-space.
* [Yakovlev, *The Existence of Non-Equivariant Gromov Tori*](https://arxiv.org/abs/2608.14688) proves intrinsic flatness, the sphere condition and minimality for equality tori, and gives nonequivariant examples in dimensions at least three. Restricting to invariant models is specific to §2.A.
* [Cheng, Hu and Yu, *Optimal Rational Spherical Designs on the Circle and Explicit Rational Designs in Higher Dimensions*, Theorems 1.1–1.2 and §6](https://arxiv.org/pdf/2611.10702) give rational circle designs and tori attaining equality. Their divisibility condition on rational circle points applies even with repetitions. A rational plane in $\mathbb R^q$ need not arrive equipped with a rational orthonormal basis. The [integer argument](curvature_bounds.md) keeps both squared lengths as parameters.
* [Eberlein, *Geometry of 2-step nilpotent groups with a left invariant metric*, §2](https://www.numdam.org/article/ASENS_1994_4_27_5_611_0.pdf) gives geometric background on such metrics and totally geodesic subgroups. The local calculation here treats arbitrary hypersurface patches and is proved from the displayed metric.

## Other numbered problems

In [Gromov's Nash survey, p. 4](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=4), item 1 is the smooth local Schläfli question, item 2 the $s_n+1$ conjecture for parallelizable manifolds, and item 3 the analytic orthogonal frame conjecture. The present §3.A belongs to the 2023 paper. An affirmative §3.A at a constant input would give ordinary smooth isometric immersion for compact sources at $s_m+1$. Failure of the additional subfree requirement at $s_5+5$ says nothing adverse about ordinary existence. [OpenAI 333](https://github.com/openai/math/blob/main/lean/docs/333.md) proves ordinary smooth immersion of every closed smooth Riemannian surface into $\mathbb R^4$. [OpenAI 334](https://github.com/openai/math/blob/main/lean/docs/334.md) concerns a local obstruction in $\mathbb R^3$.

[Item 42 in the repository](../../gromov-42-infinitesimal-inversion/PROOF.md) is a generic infinitesimal-inversion theorem. [Inversion.lean](../lean/ControlledCurvature/Inversion.lean) applies its local openness and lifting results on the counterexample. The positive result has a neighborhood of the induced metric as its domain. The prescribed metric need not be in that neighborhood. No result here implies a rigidity or filling conjecture from the [ProofAtlas 500](https://www.proofatlas.ai/open-problems/).

## Prior-work check

The search used the paper title, DOI, subfreedom, exponential hypersurfaces, controlled curvature, equality tori and rational Clifford planes. Sources included arXiv, the citation lists for the journal record in OpenAlex and Semantic Scholar, HAL, Zenodo, DataCite, Figshare, ResearchGate, Hexagon, ProofAtlas, the Wikipedia list of unsolved problems, OEIS, Prove2me, Formalpedia, the Palomar registry and indexed results for other problem catalogs. Direct requests to Preprints.org and some problem databases were blocked or timed out. Indexed results were also checked. This search establishes no priority claim.

For formalizations the search included the local repository, mathlib, Loogle, LeanSearch, Reservoir, OpenAI Math, Google DeepMind's formal conjectures and formal papers, TauCeti, CSLib Frontier, Lean Pool, Formalpedia, Open Math Agents, PrincipiaMath and the other solved-conjectures repository. The imports use existing repository modules and mathlib. No external proof files or asserted literature theorems were added.
