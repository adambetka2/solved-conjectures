import HigherMetrics.Periodic

set_option autoImplicit false
noncomputable section

namespace HigherMetrics.Audit

theorem check_psiM_quadratic : TargetPsiMQuadratic :=
  psiM_exact_quadratic

theorem check_psiM_lower_bound : TargetPsiMLowerBound :=
  psiM_no_right_inverse_le_threshold

theorem check_omegaM_lower_bound : TargetOmegaMLowerBound :=
  omegaM_no_right_inverse_le_threshold

theorem check_psiM_all_points_open : TargetPsiMAllPointsOpen :=
  psiM_all_points_openness

theorem check_omegaM_all_points_open : TargetOmegaMAllPointsOpen :=
  omegaM_all_points_openness

theorem check_periodic_open : TargetPeriodicOpen :=
  higher_periodic_openness

#print axioms HigherMetrics.psiM_exact_quadratic
#print axioms HigherMetrics.psiM_no_right_inverse_le_threshold
#print axioms HigherMetrics.omegaM_no_right_inverse_le_threshold
#print axioms HigherMetrics.psiM_all_points_openness
#print axioms HigherMetrics.omegaM_all_points_openness
#print axioms HigherMetrics.higher_periodic_openness

end HigherMetrics.Audit
end
