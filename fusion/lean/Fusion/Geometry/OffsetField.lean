module

public import Fusion.Geometry.CoilLine
public import Fusion.Geometry.PhaseInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

theorem Section.adjoint_pos (S : Section) : 0 < adjoint S.M :=
  div_pos (sub_pos.mpr S.small) (by positivity)

namespace CoilLine

variable {X : CoilLine} {S : Section} {ξ : ℝ}

theorem state (hx : X.enclosed S) (hξ : |ξ| ≤ X.U) :
    S.state S.M (X.normal S ξ) (X.tangent S ξ) := by
  refine ⟨le_of_eq (abs_of_nonneg S.nonneg), (abs_add_le ..).trans ?_,
    (abs_add_le ..).trans ?_⟩
  · rw [abs_mul, abs_of_pos S.adjoint_pos]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hξ S.adjoint_pos.le)).trans hx.1
  · rw [abs_mul, abs_of_pos S.gain_pos]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hξ S.gain_pos.le)).trans hx.2

variable (X S ξ)

theorem invariant : phase S.M (X.normal S ξ) (X.tangent S ξ) = phase S.M X.A X.Z := by
  unfold phase normal tangent adjoint gain
  ring

theorem displacement :
    S.demand S.M (X.normal S ξ) (X.tangent S ξ) = X.baseX S + ξ ∧
    S.L + S.M * X.normal S ξ - X.tangent S ξ = X.baseY S - ξ := by
  unfold baseX baseY Section.demand normal tangent adjoint gain
  constructor <;> field_simp <;> ring

theorem responds (k x y u : ℝ) :
    (Magnet.mk k S.M (X.normal S ξ) (X.tangent S ξ) u).U x y =
      (Magnet.mk k S.M X.A X.Z u).U x y + adjoint S.M * ξ ∧
    (Magnet.mk k S.M (X.normal S ξ) (X.tangent S ξ) u).V x y =
      (Magnet.mk k S.M X.A X.Z u).V x y + gain S.M * ξ := by
  simp only [Magnet.U,Magnet.V,invariant,normalField,tangentField]
  unfold normal tangent
  constructor <;> ring

theorem turns (k : ℝ) : S.rotated k (X.normal S ξ) (X.tangent S ξ) =
    S.rotated k X.A X.Z + ξ / √(1 + S.M ^ 2) := by
  obtain ⟨hu,hv⟩ := X.responds S ξ k 0 0 0
  have he : adjoint S.M + S.M * gain S.M = 1 := by unfold gain adjoint; field_simp; ring
  unfold Section.rotated
  dsimp only
  rw [hu,hv,← add_div]
  congr 1
  linear_combination ξ * he

end CoilLine

end Fusion.Geometry
