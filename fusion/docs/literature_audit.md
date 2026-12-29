# Literature comparison

## What might be new?

The [paper](fusion_paper.md) has one plausible contribution to applied analysis. It gives the same sharp decision boundary for a prescribed line source across all admitted steady outcomes and resolved landings, including positive transverse diffusion at the scale of the window. It also distinguishes equality cases by the source density at the edge. I found no equivalent theorem in the works below. This is a limited search result. It does not establish priority or resolve an independently identified open problem in divertor design.

A useful test for an equivalent result is whether it gives both directions for the same observable. The upper bound must hold on both collectors. The converse needs one ambiguous report and an unavoidable concentration on a specified collector for every command. A result about total escaping power could hold even when these conclusions fail.

## From input to collector

| Established result | Relevance to this proof |
|---|---|
| [Rogers on sublevel estimates](https://arxiv.org/pdf/math/0311013), [Gaudi and Petters on folds](https://arxiv.org/pdf/astro-ph/0112531), [Dominik on extended sources](https://arxiv.org/pdf/astro-ph/0309581) | The square-root law follows from a nondegenerate quadratic extremum. A vanishing edge weight changes the exponent. The proof must still transfer that local mass to one exit. |
| [Henrion, Junca and Velasco](https://arxiv.org/pdf/2101.06009) | The weak identity with occupation and exit measures is established. Here the key estimate is relative to the incident mass in a shrinking label band, equation (3). |
| [Helander, Hudson and Paul](https://doi.org/10.1017/S002237782100129X) and [Paul, Hudson and Helander](https://arxiv.org/abs/2108.06328) | Quantitative heat-flow bounds and topological diagnostics address transport through irregular fields. The observable here resolves lateral position within a single absorbing face under a specified source. |
| [Drivas, Ginsberg and Grayer, Theorem 1.1](https://arxiv.org/pdf/2210.09968) | Between invariant tori with fixed boundary temperatures they obtain convergence in the Sobolev norm H¹ to a one-dimensional profile under an ergodicity assumption. Such convergence alone gives no relative error for exit mass as the window shrinks. The saddle here has open trajectories. |
| [Island conduction and radiation](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/on-heat-conduction-in-a-plasma-with-a-magnetic-island/A4251DB01DF545FAFCAE6709594961B9), [field-line integration](https://arxiv.org/abs/1608.00541), [stable anisotropic diffusion discretization](https://doi.org/10.1016/j.cpc.2025.109536) | These address reduced island physics or the numerical treatment of strong anisotropy. A stability estimate for a periodic box does not establish the four-exit lower bound. |
| [Hairer, Koralov and Pajor-Gyulai](https://arxiv.org/abs/1407.0982) and [cellular transport](https://arxiv.org/abs/1607.01859) | Related singular limits around separatrices involve strong advection. The operator in the main theorem diffuses along the field and the drift results have separate assumptions. |

The distinction most likely to affect physical interpretation is the source. [FIREFLY, §2.1](https://arxiv.org/pdf/2604.11497) uses a mesh boundary and transverse displacement. [Veksler et al.](https://arxiv.org/pdf/2602.24049) combine parallel motion and cross-field kicks and optimize peak load and captured power. Neither construction establishes positive power per unit length at a tangency on the interior line in this paper. The [source calculation](physical_relevance.md) shows the consequence of weighting by crossing flux.

## From measurement to action

Bounded-error recovery already uses mutually indistinguishable states to prove lower bounds. See [Ettehad and Foucart](https://arxiv.org/abs/2004.00192) and [recovery of a quantity of interest](https://foucart.github.io/publi/DFPW_recovery_final.pdf). [Robust optimization with information decisions](https://arxiv.org/abs/2004.08490) gives a broader decision framework. Once the forbidden interval is available, choosing an extreme action and proving the converse take elementary interval arguments. The mathematical question is whether the physical observable actually induces that interval.

[Local tolerance analysis](https://arxiv.org/abs/1803.03187), [post-manufacture correction](https://arxiv.org/abs/2203.10164) and [assembly and current uncertainty](https://arxiv.org/abs/2610.33374) already connect magnetic errors to design. The paper restricts uncertainty to one direction and requires success for every state compatible with a reading. Its sensor ordering depends on that direction and on the shared bias model.

[Chen, Lu and Xu](https://arxiv.org/pdf/2612.29363) give a particularly close geometric comparison. Their saddle-orbit actions govern first-exit magnetic flux imbalance for a field-line map. The present theorem concerns deposited heat. Holding the field fixed while varying the input measure separates these quantities. [Advanced divertor geometry](https://arxiv.org/abs/1309.5289) concerns magnetic expansion near additional nulls. The stationary point here is a tangency of a source to a field line and can occur away from a null.

[Gao et al.](https://publikationen.bibliothek.kit.edu/1000194647/183907350) use W7-X infrared data to assess error compensation. [Vulnerable components at W7-X](https://iris.unica.it/handle/11584/362705) illustrate loads missed by simplified tracing. [SPARC simulations](https://www.ornl.gov/publication/impact-error-fields-and-error-field-correction-heat-fluxes-sparc) and [multi-row correction](https://iopscience.iop.org/article/10.1088/1741-4326/aec96f/meta) distinguish correction of a core harmonic from reduction of peak load. Neither the use of coils for thermal control nor that tradeoff is a novelty claim here.

## Other formal results

The [scan problem](results.md) has a different loss, residual transverse drive. Its strongest candidate contribution is a lower bound with a common positive image for every set of readings at one setting, paired with a finite adaptive upper bound. Relevant precedents include the following.

- [W7-X inference from images](https://pure.mpg.de/rest/items/item_3365523/component/file_3366100/content) and [first-hitting location distributions](https://arxiv.org/pdf/2601.20095) address inference of controls or drift from spatial data.
- [Bal and Jollivet](https://arxiv.org/pdf/1703.00691) and [Piccoli and Rossi](https://arxiv.org/abs/1304.7014) motivate separate allowances for displacement and mass error. [Robust estimation under contamination and displacement](https://arxiv.org/pdf/2311.05573) supplies related decision theory.
- [Robust phase estimation](https://arxiv.org/pdf/1502.02677) uses multiple frequencies. A sequence of such readings does not automatically correspond to one positive measure.
- [Two-ended calorimetry](https://web.mit.edu/figueroagroup/Publication_PDFs/FigueroaThesis.pdf) predates the pilot example. The example's specific content is separation between a measured and a fixed action at chosen caps.

The thermometer and angular results are indexed for review. Their priority remains unassessed. A general novelty claim for the library would require a separate comparison for each observation model.

## Search limits

The search used publisher articles, repository copies, arXiv abstracts and full texts, and selected forward citations via OpenAlex. Search combinations included magnetic islands with anisotropic heat bounds, saddle and separatrix exit distributions, sublevel estimates with vanishing density, weak exit measures, divertor correction with thermal footprints, and bounded-error recovery with control. The comparison above distinguishes the closest statements from methodological parallels. Coverage of unindexed proceedings, non-English literature and unpublished work is incomplete.
