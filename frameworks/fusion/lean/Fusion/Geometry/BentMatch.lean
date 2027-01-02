module

public import Fusion.Geometry.Bending
public import Fusion.Geometry.BentSlopes
public import Fusion.Geometry.Matched
public import Fusion.Transport.IslandBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport

variable {K k x y t : ℝ}

theorem bend_bound (hk : k ∈ Ioc 0 K) (h : |x + y| ≤ t) :
    |bend k x y| ≤ K ^ 2 * t ^ 3 / 12 := by
  have hp := hk.1
  have hn := (abs_nonneg _).trans h
  have hd := abs_sub_sin_le (k * (x+y))
  rw [abs_mul, abs_of_pos hp, mul_pow,abs_sub_comm] at hd
  rw [bend,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2), div_sub' hp.ne',
    abs_div,abs_of_pos hp]
  calc
    _ ≤ k ^ 3 * |x + y| ^ 3 / 6 / k / 2 := by gcongr
    _ = k ^ 2 * |x + y| ^ 3 / 12 := by field_simp; ring
    _ ≤ _ := by gcongr; exact hk.2

namespace Hardware

variable {S : Section} {D : Hardware} {A Z u : ℝ} {c : Cell}

theorem distortion_nonneg (D : Hardware) (K : ℝ) : 0 ≤ D.distortion K := by
  have := D.P.span
  have := D.depth
  unfold distortion
  positivity

theorem coefficient_pos (D : Hardware) (S : Section) : 0 < D.coefficient S := by
  have := D.guide
  unfold coefficient
  positivity

theorem bend_bounds (D : Hardware) (hs : S.state S.M A Z) (hu : |u| ≤ S.I) :
    |S.demand S.M A Z - u| + D.P.w + D.P.b ≤ D.sourceEnd S ∧
    |S.L + S.M * A - Z + u| + |S.M| * (D.P.w + D.P.b) ≤ D.bendHeight S ∧
    D.bendFloor S ≤ S.L + S.M * A - Z + u - |S.M| * (D.P.w + D.P.b) := by
  have hd := Section.demand_le (m := S.M) hs.2.1 hs.2.2
  rw [abs_of_nonneg S.nonneg] at hd ⊢
  have hm : |S.M * A| ≤ S.M * S.F := by
    rw [abs_mul, abs_of_nonneg S.nonneg]
    exact mul_le_mul_of_nonneg_left hs.2.1 S.nonneg
  have ha := (abs_add_le S.L (S.M * A)).trans (add_le_add (abs_of_pos S.lever).le hm)
  have he := (abs_sub _ Z).trans (add_le_add ha hs.2.2)
  exact ⟨by unfold sourceEnd; linarith [abs_sub (S.demand S.M A Z) u],
    by unfold bendHeight; linarith [abs_add_le (S.L + S.M * A - Z) u],
    by unfold bendFloor; linarith [abs_le.mp hm, abs_le.mp hs.2.2, abs_le.mp hu]⟩

theorem bent_cell (hb : D.bendFits S K) (hs : S.state S.M A Z) (hu : |u| ≤ S.I) :
    ∃ c, D.bendMatch S A Z u c := by
  obtain ⟨hx,hy,_⟩ := D.bend_bounds hs hu
  have h := D.distortion_nonneg K
  exact ⟨⟨layer D.P.a₀ S.M,D.P.R,D.C.Q,D.P.p,D.P.b,D.P.w,S.demand S.M A Z - u,
    S.L + S.M * A - Z + u,S.M,D.P.positive _,D.P.span,D.depth,D.P.width,D.P.thickness,
    by linarith [hb.2.2.2.1], by linarith [hb.2.2.2.2]⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem input_bound (hc : D.bendMatch S A Z u c) (hs : S.state S.M A Z) (hu : |u| ≤ S.I)
    (hx : |x - c.d| ≤ c.w + c.b) :
    |x| ≤ D.sourceEnd S ∧ |c.sourceY x| ≤ D.bendHeight S ∧ D.bendFloor S ≤ c.sourceY x := by
  obtain ⟨_,_,_,_,hb,hw,hd,he,hm⟩ := hc
  obtain ⟨h₁,h₂,h₃⟩ := D.bend_bounds hs hu
  have hg : |c.m * (x - c.d)| ≤ |c.m| * (c.w + c.b) := by rw [abs_mul]; gcongr
  rw [hm] at hg
  rw [← hb,← hw] at h₁ h₂ h₃
  unfold Cell.sourceY
  exact ⟨by linarith [abs_sub_le x c.d 0, show |x - 0| = |x| by simp,
    show |c.d - 0| = |S.demand S.M A Z - u| by simp [hd]],
    by rw [he,hm]; linarith [abs_sub (S.L + S.M * A - Z + u) (S.M * (x-c.d))],
    by rw [he,hm]; linarith [(abs_le.mp hg).2]⟩

end Hardware

end Fusion.Geometry
