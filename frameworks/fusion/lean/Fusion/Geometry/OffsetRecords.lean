module

public import Fusion.Geometry.OffsetField

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Diagnostic

open Set Real

variable (X : CoilLine) (S : Section) (J : Access) (k : ℝ)

theorem tilted_exact : (tilted X S J k).exactOn X.U := by
  let d := √(1 + S.M ^ 2)
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 ≤ J.total := add_nonneg J.shared J.localNoise
  refine ⟨mul_nonneg hd.le hn,?_,?_⟩
  · intro ξ _ y hy
    change |y - S.rotated k (X.normal S ξ) (X.tangent S ξ)| ≤ J.total at hy
    rw [X.turns] at hy
    change |d * (y - S.rotated k X.A X.Z) - ξ| ≤ d * J.total
    rw [show d * (y - S.rotated k X.A X.Z) - ξ =
      d * (y - (S.rotated k X.A X.Z + ξ / d)) by field_simp; ring,
      abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hy hd.le
  · intro q
    refine ⟨S.rotated k X.A X.Z + q / d,?_⟩
    intro ξ _ hξ
    change |S.rotated k X.A X.Z + q / d - S.rotated k (X.normal S ξ) (X.tangent S ξ)| ≤ J.total
    rw [X.turns,add_sub_add_left_eq_sub]
    change |q / d - ξ / d| ≤ J.total
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm,abs_sub_comm]
    exact hξ

theorem scanned_exact : (scanned X S J k).exactOn X.U := by
  have ha := S.adjoint_pos
  have hn : 0 ≤ J.total := add_nonneg J.shared J.localNoise
  refine ⟨div_nonneg hn ha.le,?_,?_⟩
  · rintro ξ _ p ⟨e,he,hp⟩
    have hz := hp 0 0 0 (by simpa using J.width) (by simpa using J.height) (by simpa using S.reach)
    rw [(X.responds S ξ k 0 0 0).1] at hz
    let x := p 0 0 0 - (Magnet.mk k S.M X.A X.Z 0).U 0 0
    change |x / adjoint S.M - ξ| ≤ J.total / adjoint S.M
    rw [show x / adjoint S.M - ξ = (x - adjoint S.M * ξ) / adjoint S.M by field_simp,
      abs_div,abs_of_pos ha]
    apply div_le_div_of_nonneg_right _ ha.le
    unfold x Access.total
    exact abs_le.mpr ⟨by linarith [abs_le.mp hz,abs_le.mp he], by linarith [abs_le.mp hz,abs_le.mp he]⟩
  · intro q
    refine ⟨fun x y u => (Magnet.mk k S.M X.A X.Z u).U x y + adjoint S.M * q,?_⟩
    intro ξ _ hξ
    let j := adjoint S.M * (q - ξ)
    have hj : |j| ≤ J.C + J.N := by
      unfold j
      rw [abs_mul,abs_of_pos ha,mul_comm,abs_sub_comm]
      exact (le_div_iff₀ ha).mp hξ
    refine ⟨trim J.C j,trim_range J.shared _,?_⟩
    intro x y u _ _ _
    rw [(X.responds S ξ k x y u).1,add_sub_add_left_eq_sub, ← mul_sub]
    exact trim_margin J.shared hj (by rw [sub_self,abs_zero]; exact J.localNoise)

end Fusion.Geometry.Diagnostic
