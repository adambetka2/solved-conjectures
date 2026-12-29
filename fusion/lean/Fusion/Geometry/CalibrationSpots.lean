module

public import Fusion.Geometry.Calibration
public import Fusion.Geometry.ChannelWidth
public import Fusion.Geometry.Landings

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Detector

open Set

variable {J : Detector} {D : Hardware} {K V : ℝ} {B : Magnet}

theorem locate (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q) {x : ℝ}
    (hx : |x| ≤ J.A) :
    ∃ z y, contact D V B z y ∧ D.P.R*z = x ∧ position D B y = x := by
  let z := x/D.P.R
  have hz : |z| ≤ D.C.Q := by
    rw [show z = _ from rfl,abs_div,abs_of_pos D.P.span,div_le_iff₀ D.P.span,mul_comm]
    exact hx.trans_eq ha
  obtain ⟨y,hy,hg⟩ := Hardware.ideal_contact hr hz
  have he : D.P.R*z = x := by unfold z; field_simp [D.P.span.ne']
  exact ⟨z,y,⟨hz,hy,hg⟩,he,by rw [position,hg,he]⟩

theorem extremes (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q) {x : ℝ}
    (hx : |x| ≤ J.A) : ∃ t, J.possible D V B t ∧ D.P.R*t.z = x := by
  obtain ⟨z,y,hc,he,hp⟩ := locate hr ha hx
  refine ⟨⟨z,y,y⟩,⟨hc,⟨z,hc⟩,?_⟩,he⟩
  simp only [hp,he,sub_self,abs_zero]
  exact J.error.1

def level (J : Detector) (i : Fin (J.n + 2)) : ℝ :=
  2 * J.radius * i.val - J.A + J.δ

theorem level_range (J : Detector) (i : Fin (J.n+2)) :
    -(J.A-J.δ) ≤ J.level i ∧ J.level i ≤ J.A-J.δ := by
  have hi : (i.val:ℝ) ≤ J.n + (1:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hz : (0:ℝ) ≤ i.val := by positivity
  unfold level
  constructor
  · linarith [mul_nonneg J.radius_nonneg hz]
  · linarith [J.partition,mul_le_mul_of_nonneg_left hi J.radius_nonneg]

theorem level_gap (J : Detector) {i j : Fin (J.n+2)} (h : i < j) :
    2*J.radius ≤ J.level j-J.level i := by
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold level
  linarith [mul_le_mul_of_nonneg_left hi J.radius_nonneg]

theorem aliases (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q) (p : J.Encoder) :
    ∃ s t, J.possible D V B s ∧ J.possible D V B t ∧
      p s.seen = p t.seen ∧ 2 * J.bias ≤ D.P.R*t.z - D.P.R*s.z := by
  have hs (i : Fin (J.n+2)) : |J.level i| ≤ J.A := by
    apply abs_le.mpr
    constructor <;> linarith [J.error.1,(J.level_range i).1,(J.level_range i).2]
  choose z y hy _ he using fun i => locate hr ha (hs i)
  have hc : ∃ i j : Fin (J.n+2), i < j ∧ p (y i) = p (y j) := by
    obtain ⟨i,j,hij,hp⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => p (y i))
      (by simp [Channel])
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,hp⟩
    · exact ⟨j,i,h,hp.symm⟩
  obtain ⟨i,j,hij,hp⟩ := hc
  have h₁ : |J.level i-J.δ| ≤ J.A := by
    rw [abs_le]
    constructor <;> linarith [(J.level_range i).1,(J.level_range i).2,J.error.1]
  have h₂ : |J.level j+J.δ| ≤ J.A := by
    rw [abs_le]
    constructor <;> linarith [(J.level_range j).1,(J.level_range j).2,J.error.1]
  obtain ⟨x,u,hu,hx,_⟩ := locate hr ha h₁
  obtain ⟨w,v,hv,hw,_⟩ := locate hr ha h₂
  refine ⟨⟨x,u,y i⟩,⟨w,v,y j⟩,⟨hu,⟨z i,hy i⟩,?_⟩,⟨hv,⟨z j,hy j⟩,?_⟩,hp,?_⟩
  · simp only [he,hx,sub_sub_cancel,abs_of_nonneg J.error.1,le_refl]
  · simp only [he,hw]
    rw [show J.level j - (J.level j+J.δ) = -J.δ by ring,abs_neg,abs_of_nonneg J.error.1]
  · rw [J.bias_eq]
    change _ ≤ D.P.R*w-D.P.R*x
    linarith [J.level_gap hij]

end Fusion.Geometry.Detector
