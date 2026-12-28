import Gromov.CurvedNonlinear

#print Gromov.Curved.Conjecture42
#print Gromov.Curved.Inverts
#print Gromov.Curved.Generic
#print Gromov.Curved.Whitney42
#print Gromov.Curved.DerivativeInversion
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.reflection_criterion
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.gap_at_minimal
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.chart_bound
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.bounded_pole
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.specialize_cone
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.bracket_position
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.no_cone_below
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.stationary_frame
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.weighted_basis
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.eigen_frobenius
#print axioms Gromov.Curved.whitney_inversion
#print axioms Gromov.CurvedNonlinear.Characteristic.Simple.no_bad_prime
#print axioms Gromov.Curved.finite_tests
#print axioms Gromov.Curved.case42
#print axioms Gromov.Curved.conjecture42
#print axioms Gromov.CurvedNonlinear.nonlinear42
#print axioms Gromov.Curved.zero_source
#print axioms Gromov.Curved.infinitesimal_inversion
#print axioms Gromov.CurvedNonlinear.nonlinear_inversion

#print Gromov.Curved.ImmersionCase
#print Gromov.Curved.GenericImmersions
#print Gromov.CurvedNonlinear.Deformations
#print Gromov.CurvedNonlinear.DeformationCase
#print Gromov.CurvedNonlinear.SharpThreshold
#print Gromov.CurvedNonlinear.EuclideanDeformations
#print Gromov.Curved.LiftMetric
#print Gromov.Curved.GraphRealization
#print Gromov.Freedom.FlexibleClass
#print Gromov.Freedom.RigidClass
#print Gromov.Freedom.GeometricTests
#print Gromov.Freedom.MultiplicityCriterion
#print Gromov.Curved.TangentForm
#print Gromov.Curved.SmoothSymmetric
#print Gromov.Curved.FiberNondegenerate
#print Gromov.Curved.chartTensor
#print Gromov.Curved.RiemannianPrediction
#print Gromov.Curved.IsCompleteLift
#print Gromov.Curved.BundleRealization

#check (Gromov.Curved.generic_immersions : Gromov.Curved.GenericImmersions)
#check (Gromov.CurvedNonlinear.sharp_threshold : Gromov.CurvedNonlinear.SharpThreshold)
#check (Gromov.CurvedNonlinear.euclidean_deformations : Gromov.CurvedNonlinear.EuclideanDeformations)
#check (Gromov.CurvedNonlinear.microflexibility : Gromov.Targets.Microflexibility)
#check (Gromov.Lifting.parametric : Gromov.Lifting.Parametric)
#check (Gromov.Curved.lift_metric)
#check (Gromov.Curved.graph_realization : Gromov.Curved.GraphRealization)
#check (Gromov.Freedom.multiplicity_criterion : Gromov.Freedom.MultiplicityCriterion)
#check (Gromov.Curved.riemannian_prediction : Gromov.Curved.RiemannianPrediction)
#check (Gromov.Curved.bundle_realization : Gromov.Curved.BundleRealization)

#print axioms Gromov.Curved.Inverts.chart_injective
#print axioms Gromov.Curved.Inverts.immersion
#print axioms Gromov.Curved.Case42.immersions
#print axioms Gromov.Curved.ImmersionCase.toCase42
#print axioms Gromov.Curved.generic_immersions
#print axioms Gromov.CurvedNonlinear.deformations_of_inversion
#print axioms Gromov.CurvedNonlinear.deformations
#print axioms Gromov.CurvedNonlinear.sharp_threshold
#print axioms Gromov.CurvedNonlinear.euclidean_pullback
#print axioms Gromov.CurvedNonlinear.euclidean_deformations
#print axioms Gromov.CurvedNonlinear.microflexibility
#print axioms Gromov.Lifting.parametric
#print axioms Gromov.Curved.lifted_transition
#print axioms Gromov.Curved.lifted_nondegenerate
#print axioms Gromov.Curved.lifted_signature
#print axioms Gromov.Curved.lift_metric
#print axioms Gromov.Curved.lift_identity
#print axioms Gromov.Curved.Along.smooth_graph
#print axioms Gromov.Curved.Along.immersed_graph
#print axioms Gromov.Curved.Along.graph_pullback
#print axioms Gromov.Curved.graph_realization
#print axioms Gromov.Freedom.case42_iff_background
#print axioms Gromov.Freedom.flexible_class
#print axioms Gromov.Freedom.rigid_class
#print axioms Gromov.Freedom.multiplicity_criterion
#print axioms Gromov.Curved.form_smooth_of_eval
#print axioms Gromov.Curved.frameVector_bijective
#print axioms Gromov.Curved.tensorValue_chartTensor
#print axioms Gromov.Curved.SmoothSymmetric.chart
#print axioms Gromov.Curved.SmoothSymmetric.pseudo
#print axioms Gromov.Curved.riemannian_prediction
#print axioms Gromov.Curved.formInChart_lift
#print axioms Gromov.Curved.lift_section_smooth
#print axioms Gromov.Curved.lift_section
#print axioms Gromov.Curved.bundle_realization

#print axioms CurvedNonlinearAudit.smooth_iff_contMDiff
#print axioms CurvedNonlinearAudit.pullback_chart_indep
#print axioms CurvedNonlinearAudit.pullback_bilinear
#print axioms CurvedNonlinearAudit.pullback_mfderiv
#print axioms CurvedNonlinearAudit.pullback_smoothTensor
#print axioms CurvedNonlinearAudit.curved_first_variation
#print axioms CurvedNonlinearAudit.euclidean_recovery
#print axioms CurvedNonlinearAudit.curvedRemainder_zero_deriv
#print axioms CurvedNonlinearAudit.minkowski_pseudoMetric
#print axioms CurvedNonlinearAudit.curved_generic_iff
#print axioms CurvedNonlinearAudit.curved_open_iff
#print axioms CurvedNonlinearAudit.curvedMaps_contMDiff
#print axioms CurvedNonlinearAudit.sharpLoss_lt_old
#print axioms CurvedNonlinearAudit.sharpLoss_ge
#print axioms CurvedNonlinearAudit.sharpLoss_asymptotic
#print axioms CurvedNonlinearAudit.denomMargin_in_domain
#print axioms CurvedNonlinearAudit.poleOrder_divide
#print axioms CurvedNonlinearAudit.five_implies_free5
#print axioms CurvedNonlinearAudit.four_implies_five
#print axioms CurvedNonlinearAudit.planarDegenerate_implies_identity

#print Gromov.CurvedNonlinear.CurvedLocallyOpen
#print Gromov.CurvedNonlinear.CurvedLifts
#print Gromov.CurvedNonlinear.curvedRemainder
#print Gromov.CurvedNonlinear.sharpLoss
#print Gromov.CurvedNonlinear.DenomMargin
#print Gromov.CurvedNonlinear.NonlinearCase42

#print axioms Gromov.CurvedNonlinear.ShiftGrowth.comp_exists
#print axioms Gromov.CurvedNonlinear.ShiftGrowth.tower_estimate
#print axioms Gromov.CurvedNonlinear.ShiftGrowth.induced_estimate
#print axioms Gromov.CurvedNonlinear.curvedRemainder_bound
#print axioms Gromov.CurvedNonlinear.curved_step_bound
#print axioms Gromov.CurvedNonlinear.SharpClock.exists_exact_seed
#print axioms Gromov.CurvedNonlinear.SharpClock.exists_large

#print axioms Gromov.CurvedNonlinear.CurvedMachine.high_explicit
#print axioms Gromov.CurvedNonlinear.CurvedSetup.improvement
#print axioms Gromov.CurvedNonlinear.CurvedSetup.run_quantitative
#print axioms Gromov.CurvedNonlinear.CurvedRun.rapid
#print axioms Gromov.CurvedNonlinear.CurvedRun.majorant
#print axioms Gromov.CurvedNonlinear.CurvedRun.limit_smooth
#print axioms Gromov.CurvedNonlinear.CurvedRun.exact
#print axioms Gromov.CurvedNonlinear.sharp_compact_inversion
#print axioms Gromov.CurvedNonlinear.curved_localized
#print axioms Gromov.CurvedNonlinear.flat_localized_sharp

#print axioms Gromov.CurvedNonlinear.sharpLoss_lt_nashLoss
#print axioms Gromov.CurvedNonlinear.sharpLoss_asymptotic
#print axioms Gromov.CurvedNonlinear.sharpLoss_le_linear
#print axioms Gromov.CurvedNonlinear.PoleControl.inv_comp
#print axioms Gromov.CurvedNonlinear.expr_pole_bound
#print axioms Gromov.CurvedNonlinear.recipe_pole_bound
#print axioms Gromov.CurvedNonlinear.recipe_opNorm_bound
#print axioms Gromov.CurvedNonlinear.linearized_correction_cost
#print axioms Gromov.CurvedNonlinear.safe_jet_radius
#print axioms Gromov.CurvedNonlinear.quantitative_curved_inversion
#print axioms Gromov.CurvedNonlinear.quantitative_plan_inversion

#print axioms Gromov.CurvedNonlinear.pullback_smooth
#print axioms Gromov.CurvedNonlinear.curved_one_patch
#print axioms Gromov.CurvedNonlinear.curved_rounds
#print axioms Gromov.CurvedNonlinear.curved_locally_open
#print axioms Gromov.CurvedNonlinear.CurvedBatch.rapid
#print axioms Gromov.CurvedNonlinear.CurvedBatch.majorant
#print axioms Gromov.CurvedNonlinear.CurvedBatch.limit
#print axioms Gromov.CurvedNonlinear.curved_local_inverse
#print axioms Gromov.CurvedNonlinear.localClass_open
#print axioms Gromov.CurvedNonlinear.localClass_inverts
#print axioms Gromov.CurvedNonlinear.curved_single_box_repair
#print axioms Gromov.CurvedNonlinear.curved_box_step
#print axioms Gromov.CurvedNonlinear.curved_carried_all
#print axioms Gromov.CurvedNonlinear.curved_lifts_localClass
#print axioms Gromov.CurvedNonlinear.curved_open_and_lifts_of_generic_inverts
#print axioms Gromov.CurvedNonlinear.curved_lifts_compact

#print axioms Gromov.CurvedNonlinear.case42_nonlinear
#print axioms Gromov.CurvedNonlinear.case42_nonlinear_compact
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_n_le_9
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_nine_forty_six
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_reorder
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_fifteen_123
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_nineteen_194
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_twenty_three_281
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_through_two
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_free
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_finiteAlgebra
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_finiteMetric
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_periodic
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_ten_fifty_six_periodic
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_compact_local_finiteAlgebra
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_compact_local_finiteMetric
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_manifold_chart_open
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_manifold_regular_region_dense

#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_of_minor
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_of_eval_minor
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_of_ge_slots_add_n
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.flat_lift_of_ge_slots_add_n
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.no_persistent_of_ge_slots_add_n
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.V24_mul_M24_eq_two
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.symbolAt_zeroPrime_two_four
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.flat_lift_two_four
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.no_persistent_two_four
#print axioms Gromov.CurvedNonlinear.SyzygyFlat.cubic_flat_adjoint_injective

#print axioms Gromov.CurvedNonlinear.TenFiftySix.five4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.steer4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.raw_data4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.single_independent4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.member_room4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.have_dyad4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.image_eq4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.prescribe4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Five.lift
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.simple
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.diverge
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.not_onto
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Free5.planar_of_identity
#print axioms Gromov.CurvedNonlinear.TenFiftySix.ten_fifty_six_moving_planar
#print axioms Gromov.CurvedNonlinear.TenFiftySix.Five.joint
#print axioms Gromov.CurvedNonlinear.TenFiftySix.affineRowTable_eq
#print axioms Gromov.CurvedNonlinear.TenFiftySix.endpointRowTable_eq
#print axioms Gromov.CurvedNonlinear.TenFiftySix.affineCert_ok
#print axioms Gromov.CurvedNonlinear.TenFiftySix.endpointCert_ok
#print axioms Gromov.CurvedNonlinear.TenFiftySix.affine_blind_zero
#print axioms Gromov.CurvedNonlinear.TenFiftySix.endpoint_blind_zero
#print axioms Gromov.CurvedNonlinear.TenFiftySix.pencil_blind_zero
#print axioms Gromov.CurvedNonlinear.TenFiftySix.DrivenLine.visible
#print axioms Gromov.CurvedNonlinear.TenFiftySix.matched_line
#print axioms Gromov.CurvedNonlinear.TenFiftySix.direction_line
#print axioms Gromov.CurvedNonlinear.TenFiftySix.layer_killed_loss4
#print axioms Gromov.CurvedNonlinear.TenFiftySix.no_symplectic_isotropic_residual4

#print axioms Gromov.CurvedNonlinear.PersistentTenFiftySix.no_residualPoint4
#print axioms Gromov.CurvedNonlinear.PersistentTenFiftySix.no_persistent_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.PersistentTenFiftySix.dilation_lift_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingM1.no_moving_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_B1b_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_B2b_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_Brk2_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.QA_or_QB_ne_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_BlamA_zero
#print axioms Gromov.CurvedNonlinear.MovingM2Cert.hidden_BlamB_zero
#print axioms Gromov.CurvedNonlinear.MovingM2R3.Hidden_conj
#print axioms Gromov.CurvedNonlinear.MovingM2R3.fixedB_pole_limit
#print axioms Gromov.CurvedNonlinear.MovingM2R3.R3Ex_conj
#print axioms Gromov.CurvedNonlinear.MovingM2R3.stationary_witness_R3
#print axioms Gromov.CurvedNonlinear.MovingM2R3.hidden_B4c_R3_zero
#print axioms Gromov.CurvedNonlinear.MovingM2R3.B4c_covariant_zero
#print axioms Gromov.CurvedNonlinear.MovingM2.no_stationary_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.no_direction4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.exclude4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.no_displacement_loss4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.no_displacement_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.persistent_only_loss4
#print axioms Gromov.CurvedNonlinear.MovingTenFiftySix.ten_fifty_six_persistent_only
#print axioms Gromov.CurvedNonlinear.ten_fifty_six
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_ten_fifty_six
#print axioms Gromov.CurvedNonlinear.curved_nonlinear_ten_fifty_six_compact
#print axioms Gromov.CurvedNonlinear.dilation_lift_ten_fifty_six
