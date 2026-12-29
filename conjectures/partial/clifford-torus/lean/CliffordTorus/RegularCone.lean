module

public import CliffordTorus.ConeSymbol

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered.Cone

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

open scoped ContDiff
open Gromov.Jets Gromov.LocalDecomp Gromov.LocalDecomp.FlatGermThree
open Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Nash Gromov.Targets

open Gromov.LocalDecomp.Multiplier37

theorem local_multiplier (x : R 3) :
    ∃ b ∈ Universal.ideal 3 7, read coneTorus37Coord_analytic b x ≠ 0 := by
  have hh : read coneTorus37Coord_analytic multiplier37 0 ≠ 0 := by
    rw [read_denom _ (weight_le_of_mem_coeffs multiplier37_mem_coeffs)]
    exact coneTorus37Coord_multiplier_ne_zero
  apply universal_of_prime (includeJets FieldData) D (include_differential _)
    (forget (auxiliary x)) (retract _) (shift_commutes _) (RingHom.ker_isPrime _)
    _ ⟨_,multiplier37_mem_ideal_uncond,live_at_every_point _ hh x⟩
  intro J hJ hm
  apply exclude (x := x) hJ
  intro c d hc
  simp only [dd_f]
  simp only [d_f] at hc ⊢
  exact hm c d hc

theorem regular_cone : RegularCone := by
  have he : angular coneTorus37 = coneTorus37Coord := funext coneTorus37_expMap_eq
  have hr : RegularFlatTorusImmersion 3 7 coneTorus37 := by
    have hh : ContDiff ℝ ω (angular coneTorus37) := he.symm ▸ coneTorus37Coord_analytic
    apply regular_of_local hh
    · rw [he]
      exact coneTorus37Coord_flat
    · revert hh
      rw [he]
      intro
      exact local_multiplier
  exact ⟨hr,TorusPerturb.torus_perturbation_of_regular hr⟩

end CliffordTorus.Ordered.Cone
end
