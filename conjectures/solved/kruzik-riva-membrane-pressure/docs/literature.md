# Literature and status check

Literature review for PR #46, 29 December 2026.

## Primary sources

1. **M. Kružík and F. Riva**, *The Effects of Pressure Loads in the Dimension Reduction of Elasticity Models*, *Journal of Nonlinear Science* **36**, 37 (2026), Received 1 December 2025, Accepted 13 March 2026. [DOI 10.1007/s00332-026-10254-y](https://doi.org/10.1007/s00332-026-10254-y) · [Open author reprint (UTIA CAS)](https://library.utia.cas.cz/separaty/2026/MTR/kruzik-0648729.pdf).
   - Introduces the membrane $\Gamma$-convergence theorem under constant pressure live loads (Theorem 1.2, pp. 10–11) under hypotheses (1.3a)–(1.3c) (p. 7).
   - States Conjecture (2.1) on p. 15 (previewed as Eq. (0.1) on p. 4) and proposes the explicit $p = 3$ test density in Section 2.1 (pp. 15–16).
2. **M. Kružík and F. Riva**, *The effects of pressure loads in the dimension reduction of elasticity models*, [arXiv:2504.15864v2](https://arxiv.org/abs/2504.15864) (v1: 22 Apr 2025; v2: 28 Nov 2025; [HTML](https://arxiv.org/html/2504.15864v2)).
   - Preprint version of the JNS 2026 article with the same conjecture (0.1) / (2.1) and the same Section 2.1 example (hypotheses numbered (1.8a)–(1.8c), main theorem numbered Theorem 1.4).
3. **T. H. Giang and F. Riva**, *Von Kármán theories for thin elastic shells subject to pressure*, [arXiv:2610.06048v1](https://arxiv.org/abs/2610.06048) (5 Oct 2026; [HTML](https://arxiv.org/html/2610.06048v1)).
   - Extends the pressure-loaded plate analysis to shells in the von Kármán regimes. This does not establish whether the free-membrane conjecture was open.
4. **Open-problem catalogue entry IIS-L-24979**, [isitsolved.com/longlist/IIS-L-24979](https://isitsolved.com/longlist/IIS-L-24979) (checked 29 Dec 2026).
   - The catalogue labels the source “Posed in a paper”. Its entry alone cannot establish open status.

## Background works cited in the primary source

Kružík–Riva (2026) builds the membrane reduction and envelope definition directly on:

- **H. Le Dret and A. Raoult** (1995), *The nonlinear membrane model as variational limit of nonlinear three-dimensional elasticity*, cited for $\alpha = 0$ membrane dimension reduction (pp. 3, 6, 11, 14).
- **O. Anza Hafsa and J.-P. Mandallena** (2006, 2008), cited for the weak growth condition (1.3c) compatible with the orientation-preserving blow-up $W(F) = +\infty \iff \det F \le 0$ (pp. 6, 11, 14; Remark 1.1 in arXiv:2504.15864v2).
- **B. Dacorogna** (2008), *Direct Methods in the Calculus of Variations*, cited on p. 10 for the quasiconvex envelope $\mathcal{Q}$.
- **G. Friesecke, R. D. James, and S. Müller** (2002, 2006), cited for the hierarchy of plate theories across $\alpha \ge 1$ (pp. 3, 8, 12–13).

## What the papers add

**The instability mechanism and Airy law have precedents.** The strongest candidates for distinct results are the exact pressure-difference range in the [free-membrane paper](membrane_pressure.pdf) and the pressure-to-stress criterion and transmission argument in the [clamped disk paper](clamped_pressure.pdf). These are paper arguments. A search that finds no exact match cannot establish priority.

### Buckling under a volume load

1. **Pressure versus shrinkage.** Equation (1.29a) of [Kružík and Riva](https://library.utia.cas.cz/separaty/2026/MTR/kruzik-0648729.pdf) already gives the isotropic pressure coefficient. In Section 5 of the disk paper, completing the square yields the preferred planar strain $-sI/(2+3L)$ in each phase. Thus the reduced mechanism is differential contraction. [Pezzulla et al.](https://arxiv.org/abs/1504.03010) studied swelling mismatch in a disk and annulus. [Morimoto, Ashida and Tomita](https://doi.org/10.1016/j.ijmecsci.2020.105610) studied partial shrinkage of a free annulus. [Pamulaparthi Venkata et al.](https://arxiv.org/abs/2506.04148) varied moduli in membranes under edge tractions.
2. **Interface localization.** [Coman](https://doi.org/10.1007/s00707-012-0761-6) and [Coman and Liu](https://doi.org/10.1177/1081286513493108) studied two concentric bonded annuli with piecewise elastic properties and loading at their rims. [X. Liu, Glasgow PhD thesis, 2013](https://theses.gla.ac.uk/4154/1/2013liuphd.pdf), Chapter 4, treats the interface modes and asymptotic reduction in detail. A material interface can already localize wrinkles in those problems.
3. **Leading constants.** [Coman and Bassom (2007)](https://doi.org/10.1016/j.jmps.2007.01.006) has a [2012 erratum](https://doi.org/10.1016/j.jmps.2012.02.010). The comparison uses the subsequent formulas in [Coman and Liu, p. 877](https://doi.org/10.1007/s00033-012-0237-5) and [Liu, pp. 59–60, (3.37)–(3.41)](https://theses.gla.ac.uk/4154/1/2013liuphd.pdf#page=69). If $\mu^2$ is the multiplier of the stress divided by the outer bending coefficient, $r_0$ the critical radius and $R_0$ the corresponding radial stress, set $M=\mu r_0\sqrt{R_0}$. For the compressive depth $\Delta$ at onset, both leading laws reduce to

   $$m^2\sim(\zeta/3)^{3/4}M^{3/2},\qquad \Delta/R_0\sim4(\zeta/3)^{3/4}M^{-1/2},$$

   where $-\zeta$ is the first Airy zero. Section 6 shows the change of variables. Inverting gives the powers $-4$ for the critical load multiplier and $-3/2$ for the mode number in terms of the stress depth. See also [Taylor et al., Eq. (17)](https://arxiv.org/pdf/1411.6823#page=10). Neither these powers nor the two leading constants support a novelty claim.
4. **Specific disk result.** For a solid core with first Lamé parameter zero, shell parameter $L>0$, unit shear modulus and a clamped unit rim, the hoop stress on the outer side of radius $a$ at unit load is $(4-L+3La^2)/(2(2+L+La^2))$. Its sign gives the criterion in Theorem 1.1. The proof uses the full disk quotient and derives the zero trace from vanishing mass in the tensile core. The core is free to move at the interface. I found no earlier derivation of this precise combination of hypotheses. This is a threshold for limiting minimizers, with the thin-plate limit taken first. No finite-thickness bifurcation theorem follows from this argument.
5. **The relaxed ring.** [Bella and Kohn, PCMI notes, Sections 2 and 5](https://math.nyu.edu/~kohn/pcmi/annulus-problem-notes-for-pcmi.pdf) already give a logarithmic displacement in the relaxed region of a traction-loaded annulus. See also [their nonlinear result](https://doi.org/10.1002/cpa.21471) and [Marziani's next-order analysis](https://arxiv.org/abs/2605.19598). The disk calculation determines the free boundary by matching to both core and clamp and identifies the same total matrix measure for all almost minimizers. For $h^2\ll\varepsilon\ll h$ Corollary 2.2 shows that the measure comes entirely from transverse slopes. This identification is left open for general $\gamma=1$. The leading energy alone does not determine wavelength.

### Dimension reduction and free membranes

- [Conti, Maggi and Müller, Theorem 1](https://www.mis.mpg.de/publications/preprint-repository/article/2005/issue-54) already give the clamped relaxed Föppl displacement theory with a measure correction including the boundary. [Tobasco](https://arxiv.org/abs/1906.02153) uses defect measures for shallow shells. [Bołbotowski](https://doi.org/10.1007/s00245-024-10143-4) gives tensile stress duality. In the disk paper the extra content to assess is simultaneous convergence of the through-thickness strain and total matrix measure with a determinant load. Theorem 7.2 compares the joint limit with the small-pressure limit of an already reduced pointwise density for finitely many phases. It does not derive fixed-pressure dimension reduction for arbitrary measurable composites.
- The metric minimization formula predates this PR. See [Pipkin](https://doi.org/10.1093/imamat/52.3.297) and [Le Dret and Raoult](https://www.ljll.fr/ledret/publis/preprints/1995-4.pdf). The operator-norm ball for a single rotation well appears in [Chaudhuri and Müller, (17)](https://cvgmt.sns.it/document/670/). The paper credits Neon for the counterexamples. The material-specific conclusions in Theorem 3.1 are strict metric convexity down to pressure $-1$ (excluded), the exact range of every pressure difference and the full equality set at the lower endpoint. I found no prior calculation of this range.
- The compactly supported cell infimum is infinite at deficient rank. The distinction from the finite quasiconvex envelope follows from the growth theorem used in [Anza Hafsa and Mandallena, Section 2.3](https://arxiv.org/pdf/math/0507310). Section 2 of the free-membrane paper explains why restricting the **minorant tests** to smooth compact supports gives the same envelope here.

## Search coverage

OpenAlex and Semantic Scholar both indexed [Giang and Riva](https://arxiv.org/abs/2610.06048) and [the cohesive fracture paper](https://doi.org/10.1137/26M1864685) as citing the published pressure article. Neither reports a resolution of (2.1). Citation searches also followed the 2007 annular papers, Coman's WKB paper and the bonded-annulus paper. The comparison of constants uses the displayed equations in the 2013 paper and thesis. Some earlier journal records, including the partial-shrinkage study, were accessible only in abstract or bibliographic form.

Searches covered pressure live loads, partial shrinkage, mismatched growth, eigenstrain, bi-annular plates, Lamé wrinkling, Airy onset and quasiconvex membrane relaxation. They included arXiv full text, HAL, Zenodo, DataCite, Figshare, ResearchGate and indexed repository pages. Preprints.org blocked direct search. Indexed searches there and in problem catalogues were supplementary. Citation coverage is incomplete, especially for recent preprints and records without searchable full text.
