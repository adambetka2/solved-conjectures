# What must a stellarator measure to control exhaust?

Research proposal, 28 December 2026. No theorem here has been checked in Lean. The question below is our synthesis. Its priority is unsettled. Complete the repository's prior-work checks and lock a specific model in Lean before proof work.

## The decision

Before a long pulse, can the same bounded coil correction protect every target patch in every state consistent with the commissioning measurements? If it cannot, would another diagnostic, a different actuator or a change in divertor geometry help? Start with steady, attached operation and fixed input power. Changing the power to zero must never count as a solution.

[Gao et al.](https://publikationen.bibliothek.kit.edu/1000194647/183907350) measured all ten W7-X divertor units and improved heat-load symmetry through 1/1 and 2/2 corrections. Symmetry alone permits equally overloaded units. [Killer et al.](https://publikationen.bibliothek.kit.edu/1000193138/181002335) report field-reversal effects on density distributions and a discrepancy with drift-free modelling. Reversal is a valuable test because the tensor bbᵀ is invariant under b ↦ −b while an E × B drift at fixed E reverses. A density discrepancy alone does not quantify a heat-flux error.

[Divertor shape optimization](https://arxiv.org/abs/2602.24049) already considers peak loads, captured power and varying diffusivity in a fixed equilibrium. [Stochastic coil optimization](https://arxiv.org/abs/2610.33374) already treats manufacturing, assembly and current errors. [Optimal recovery](https://foucart.github.io/publi/DFPW_recovery_final.pdf) already studies inference of quantities of interest from limited observations. The candidate contribution is a sharp, physically scaled bound on the loss from incomplete information for a controlled transport PDE, with matching examples and a realizable correction.

## Target

Fix a design d. Let x ∈ X describe admissible coil displacement, plasma response, edge flows, source profile and transport uncertainty. Let y = H(x) + e with e ∈ E be measurements taken before correction, possibly from a specified commissioning scan. Include calibration bias. For each attainable y let Xᵧ be the consistent states. Let U encode current and engineering limits. Let L(x,u) be the maximum normalized constraint violation, including patch heat flux divided by its allowable limit minus one, unintended wall deposition and a minimum captured power fraction. Include a separate confinement requirement before interpreting a result as useful for a reactor.

Define three values, assuming compact sets and continuous losses where minima are used.

- Vfull = supₓ minᵤ L(x,u)
- Vobs = supᵧ minᵤ sup_{x ∈ Xᵧ} L(x,u)
- Vfixed = minᵤ supₓ L(x,u)

Then Vfull ≤ Vobs ≤ Vfixed. The middle value allows arbitrary one-shot choices for each reading. Feedback with latency, continuity requirements or a changing state needs a separate theorem. The design objective is the largest uncertainty radius with Vobs ≤ 0 at fixed performance. Report both a lower and an upper bound on this radius.

If Vfull > 0, even perfect state knowledge cannot guarantee the specification with this hardware and operating point. If Vfull ≤ 0 < Vobs, exhibit an ambiguous reading and incompatible corrections. If Vobs ≤ 0 < Vfixed, publish the measurement-dependent correction and prove its margin. If Vfixed ≤ 0, no diagnostic is needed for this particular guarantee.

## Theorem sequence

1. **Finite obstruction.** Write Sₓ = {u ∈ U | L(x,u) ≤ 0}. Feasibility at y is exactly nonempty intersection over Xᵧ. For compact convex U in m dimensions and closed convex Sₓ, compactness and Helly give a witness of at most m+1 states for failure. Two suffice for a single scalar actuator. This is standard mathematics. For nonlinear losses use convex outer approximations to prove failure and inner approximations to prove success. Do not apply Helly directly to disconnected safe sets.

2. **Response and sensing.** For a linearized signed imbalance a(x) + cu with |u| ≤ I, let [l,h] enclose the exact range of a on a measurement fibre with sharp endpoints. The optimal worst absolute residual is (h−l)/2 + max(0, |(h+l)/2|−|c|I). Cancel the midpoint, clipping at the current limit. The two terms distinguish ambiguity from actuator saturation. Use this identity as a regression test. In the multi-patch problem derive the dual adverse combinations of loads and project their sensitivities onto the available diagnostics, accounting for noise. A large invisible state direction matters only if it changes the required action.

3. **Transport.** Start on a specified open-field domain with a magnetic island, source, divertor and competing wall patches. A first nondimensional model is
   J = −[bbᵀ + ε(Id−bbᵀ)]∇T + vT, div J = S,
   with unit b from the corrected field, ε > 0 the perpendicular to parallel conductivity ratio, divergence-free tangential drift v, prescribed nonnegative source of fixed integral, J·n = κT on absorbing patches with κ positive, and zero normal flux elsewhere. Derive the weak problem, energy estimate, conservation and adjoint patch sensitivities. The Robin boundary condition is a model choice. Bound finite-area averages first. To claim a peak bound require a spatial regularity estimate or a validated thermal response at the material scale. A patch average can hide a hot spot.

4. **Main analytic target.** In a fixed island geometry with a hyperbolic X-point, derive matching upper and lower bounds on Vobs − Vfull as ε, noise and field uncertainty vary. Identify which near-separatrix perturbations are both poorly observed and expensive to correct. Start with a local saddle matched to an outer return map and two competing exits. Compare a transverse exit with a grazing one. Derive the transition scale from the transport equation. A divergent energy estimate alone cannot establish divergent load sensitivity. At fixed ε bound the nonlinear response remainder uniformly over the entire uncertainty and control sets. Transfer minimax values with that error budget. If the bound consumes the margin, retain the nonlinear PDE or partition the domain. Do not extrapolate a derivative through a topology change.

5. **Sustained operation.** Replace prescribed drift by a validated closure with bounded discrepancy, include cross-field transport and a dynamic wall temperature, then evolving plasma response, delayed sensors and rate-limited actuators. Prove a controlled invariant set for a specified duration or exhibit indistinguishable histories requiring conflicting actions before the next observation. Require a separate power balance and core performance model. An exhaust theorem alone cannot establish net electricity.

## First falsification experiment

Reproduce the direction and ordering of the measured 1/1 and 2/2 scan responses before attempting a design recommendation. Seek calibrated infrared maps, currents, geometry and uncertainty estimates from the experiment. Published plots alone cannot certify a machine. Compare fixed settings, full-information optimization and measurement-based control on identical states. Withhold complete scans and field polarity from fitting. Treat polarity as known to the controller. Test magnetic readings alone, then add a prior infrared scan, then a flow-sensitive observable. Compare against a stronger actuator under the same loss. Preserve source power and track where all the heat goes.

Stop the diagnostic branch if the full-information case already fails, or if the fixed setting succeeds throughout the justified range. Stop the model claim if held-out responses escape its stated discrepancy envelope. A failure to find an adversarial pair numerically is inconclusive.

## Formal dependencies and release

- [Slice.minimax](../frameworks/constraints/lean/Gromov/Physics/Observation/Minimax.lean) treats reconstruction on a special infinite-dimensional Einstein slice. Extract the indistinguishability argument and replace reconstruction distance by incompatible safe actions.
- [CostLaw.right_inverse](../frameworks/constraints/lean/Gromov/Physics/CostLaw/Uniform.lean) and [nearFlatGaussCostTarget](../frameworks/constraints/lean/Gromov/Physics/YangMills/WeakGauss/NearFlat.lean) motivate matching cost estimates. Their constants and operators are problem-specific.
- [Gromov methods](../frameworks/methods/README.md) suggest separating correction directions from free motions. A finite coil bank cannot generally invert a distributed field map. Prove estimates on the actual controlled outputs. Use nonlinear iteration with derivative loss only if the estimates demand it.
- Check [PlasmaLean](https://siddhartha-gadgil.github.io/PlasmaLean/verified-numerics.html) for overlapping definitions and certificate infrastructure before implementation. Verify licences and exact hypotheses.

Release the locked quantifiers, proof dependencies, nondimensionalization, admissible uncertainty sets and provenance, reproducible benchmark, independent holdouts, witnesses, policies and unresolved assumptions together. Separate kernel-checked mathematics, numerical evidence and experimental validation.
