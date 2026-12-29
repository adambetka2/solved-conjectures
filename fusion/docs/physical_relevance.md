# Does the divertor model predict a machine decision?

These calculations examine the [paper](fusion_paper.md) and the separate [pilot result](results.md). They are analytic checks outside the formal proofs. The alternative sources change the mathematical problem.

## Assessment

The pilot theorem gives examples where one observation permits a command that meets two model caps and every fixed command fails a specified model test. It gives no calibrated choice of probe, amperes, electrode voltage or permissible heating power for an existing machine. The largest uncertainty for the magnetic threshold is how power enters the cell. The largest uncertainty for the electric pilot is whether the velocity field and calibrated signal can coexist in a discharge.

## 1. The source can create or remove the apparent need for correction

In §2 of the paper the feed lies on the physical line y=L. Its two random coordinates both enter through one scalar ξ. The parameter w spreads power **along** the line. It gives the source no thickness normal to that line. For fixed source width, a stationary point inside the populated interval can have positive power per unit ξ even at tangency.

Write λ=XY for the bent field label, D=1+m² and B=G(U,V_f,ℓ). The field identity in §5 gives

    ∂ξ λ(ξ,L) = −D V_f(ξ,L) = −(D/G) B·n,    n=(0,1,0).

Thus the precise event that generates concentration is tangency to the injection line. Consider two interpretations of that line.

**Prescribed deposition.** An independent source deposits positive power per unit distance. For a quadratic stationary point, a label band of half-width d collects order √d power. A bounded separatrix clearance and the transport estimates then matter for how much reaches an actual patch.

**Crossing from upstream.** A bounded parallel heat flux q∥ crossing that line supplies power per unit distance proportional to |q∥| |B·n|/|B|, or its incoming part. This is the usual projection of a vector flux onto a surface, also used at receiving surfaces in [HEAT](https://www.osti.gov/servlets/purl/2575667#page=6). Using the identity above it is bounded by a constant times |∂ξ λ| since |B|≥Gℓ. For a uniform bound after normalization, require the total crossing power bounded below, or the normalized parallel flux uniformly bounded. The curvature bound in §3 gives at most two monotone branches. On each, changing variables to λ cancels the Jacobian. Every band now receives O(d) power, including at the fold.

For a direct fixed-power check let ξ range from −1 to 1 and λ=ξ². Both of these densities have integral one.

| Input density | Power with 0≤λ≤d | At d=0.01 | At d=0.0001 |
|---|---:|---:|---:|
| 1/2 | √d | 10% | 1% |
| Absolute value of ξ | d | 1% | 0.01% |

**A second way to remove the singularity.** Suppose a feed has bounded power per unit area in (X,Y), supported where X≥l>0. Changing (X,Y) to (X,λ) gives a label density at most the area density bound times log(R/l). The chart determinant D h_c, with h_c=cos(kz), stays positive under the stated bend restrictions. A fixed, bounded two-dimensional source in physical coordinates therefore also has a bounded label density on this pad. This argument need not be uniform if the source becomes thinner as diffusion decreases. A thin source can still show substantial concentration over a finite range of resolutions.

**What about positive diffusion?** Suppose equation (3) extends to the new input with the same operator, support, test identities and a normalized label density bounded by M. For its weight W the input expectation is at most π M d. On the band W≥1/2, and 32 ℬ a²≤d² makes the relative error at most 7/32. Hence

    output band mass ≤ 2 (1+7/32) π M d = (39/16) π M d.

The same bounded-slope landing and O(h) registration requirements of §2 transfer this to O(h) mass in physical windows if d is proportional to h. The barrier argument in [LocalizedPower.lean](../lean/Fusion/Transport/LocalizedPower.lean) suggests this generalization, but [the actual target](../lean/Fusion/Transport/Resolution.lean) uses the manuscript's feed. One must still verify existence and the generalized balance. A genuine incoming boundary condition may change the operator's boundary problem.

**Implication.** In this alternative class, with common constants across commands and states, the specific asymptotic boundedness test could pass even at zero correction. Other loads could still exceed material limits. A finite perpendicular supply, local heating or an inlet whose width changes with diffusion could restore a concentration effect. [FIREFLY §2.1](https://arxiv.org/pdf/2604.11497) launches energy on a mesh boundary and includes transverse jumps. [Veksler et al.](https://arxiv.org/pdf/2602.24049) combine parallel streaming and cross-field kicks. Neither establishes the manuscript's injection law on an interior cut. The discriminating measurement is the power per unit magnetic label entering the cell across a range of widths and commands.

## 2. Is the prescribed field an equilibrium?

For the guide-independent curved field in [Magnet.lean](../lean/Fusion/Geometry/Magnet.lean), the static scalar-pressure test uses J=curl B/μ₀ and J×B=∇p, as in [the magnetostatic equations (1)–(3)](https://arxiv.org/pdf/1209.5843). Here J has only a guide component, J₃=G[1−cos(2kz)]/μ₀, where z is the manuscript's transverse phase coordinate. Since X+Y=sin(kz)/k, the chart identities give (U∂x+V_f∂y)z=X−Y. The guide component of curl(J×B) is therefore

    (2kG²/μ₀) sin(2kz) (X−Y).

This is generically nonzero for k>0. A scalar pressure alone cannot support this exact field in the interior. This calculation does not invalidate prescribed-field transport, the vacuum limit or a local approximation. A flowing, externally forced or more general plasma can have additional stresses. To claim a realizable equilibrium, estimate the residual against those terms or repeat the estimate on an equilibrium-derived field. Small k makes the residual small on a fixed box but does not bound its effect on a critical threshold.

## 3. What the finite pilot actually buys

[FinitePilotTarget](../lean/Fusion/Geometry/FinitePilot.lean) is the clearest finite control example. An uncertain scalar drive lies in [−1/2,1/2]. A pilot measurement of the right sink fraction followed by the clipped command in Deployment.setting ensures residual at most 3/16 and both selected end caps. Any fixed command fails one end cap for some drive. The theorem includes existence of nominal records. The end caps are set around a model baseline, with reserve 0.125–0.15625% of incident power. The readout allowance is 0.02% of pilot input. The composed resistance-coordinate error is at most 0.0001. The pilot and production must share the normalized feed, drift parameters and transport coefficients. Pilot safety, actuation cost, wall lifetime and the transient are outside that result.

**Dimensional check.** Define χ⊥=κ⊥/C_v as in a single effective heat equation and let v_phys be the in-plane physical advection velocity. The coordinate map has operator norm at most √D. With $k_0$ the scale of the parallel term, the assumed normalization gives |v|≤√D (C_v/k₀)|v_phys| and k₀/C_v=Dχ⊥/a². In the pilot drift model the two velocity basis vectors are orthogonal with norm √(X²+Y²). Even allowing the tangential error 1, the eligible range implies

    |v| ≥ 39 h_c r R/6,    h_c ≥ √0.96,    r ≥ 1/1.05.

Consequently, because a≤R/100,

    |v_phys| R / χ⊥ ≥ 39 √0.96 × 10000 √D / (6 × 1.05) > 60,650.

This bound applies only on the feed in this benchmark. For illustration, R=1 m and χ⊥=0.5 m²/s require over 30 km/s. The latter is an illustrative scale from the edge diffusivity discussion in [Veksler et al., §2](https://arxiv.org/pdf/2602.24049). An electron diffusivity need not equal this model's effective coefficient. [Killer et al.](https://publikationen.bibliothek.kit.edu/1000193138/181002335) report typical W7-X flows of a few km/s. Compatibility depends on the local scales and the choice of effective coefficient. At 3 km/s and R=1 m the same necessary inequality would require χ⊥ below about 0.05 m²/s. R denotes the local chart half-width.

There is a second actuator question. In the pilot model, applying the field derivative to the potential gives h_c ω (X²+Y²)/(b_E D), replacing ω by ω+j under control. Changing the drive therefore changes a parallel electric component. The model does not close the parallel current or derive the voltage pattern from electrodes. [J-TEXT bias experiments](https://iopscience.iop.org/article/10.1088/1741-4326/ae5c1b/meta) already demonstrate active modification of divertor asymmetry and identify parallel return flow as relevant. [W7-X potential measurements](https://publikationen.bibliothek.kit.edu/1000181264) show spatial structure tied to island geometry. The open question is which of these drives can be produced while preserving the other inputs.

## 4. Decision experiment before more formalization

Use one 3D field and fixed engineering limits. For each of several held-out coil settings, extract the incoming power by magnetic label from a transport calculation independently of the observed plate heat. Compare line deposition, flux-weighted crossing and finite-thickness supply at equal total power. Use actual optical resolution and perpendicular diffusion. Predict the dangerous command interval before inspecting held-out windows. Compare absolute peak, captured power, wall deposition and the chosen corrective action with the existing controller. Repeat with a measured shot if the 3D test passes.

If plausible input laws disagree about whether any correction is needed, report the discrepancy explicitly. If the measured source regularizes the fold, replace the asymptotic boundedness objective with a finite heat limit. If concentrated supply persists over accessible scales, the localized transport estimate becomes a candidate tool for bounding that risk. That is the point at which further proof investment can be tied to a machine decision.
