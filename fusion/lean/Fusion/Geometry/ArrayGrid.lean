module

public import Fusion.Geometry.CrestMotion
public import Fusion.Geometry.SettingGrid

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}
variable {L U κ m R : ℝ}
variable {n : ℕ} {Y₀ Z₀ : Fin n → ℝ}

theorem one_sided (O : Optic) (hn : 0 < n) (hr : 0 ≤ r) :
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ O.band r) ∧
      ∀ j ∈ O.band r, ∃ i, j-a i ∈ Icc 0 (2*(r/n)) := by
  obtain _|n := n
  · omega
  let J := mesh n
  let a := fun i : Fin (n+1) => O.focus+r*(J.weight i-J.radius)
  refine ⟨a,?_,?_⟩
  · intro i
    have hh := mesh_endpoint n i
    change J.weight i-J.radius ∈ Icc (-1) 1 at hh
    unfold a
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hh.1 hr,
      mul_le_mul_of_nonneg_left hh.2 hr]
  intro j hj
  let u := (j-O.focus)/r
  have ht : |j-O.focus| ≤ r := abs_le.mpr ⟨by linarith only [hj.1],by linarith only [hj.2]⟩
  have hu : |u| ≤ J.A := by
    change |(j-O.focus)/r| ≤ 1
    rcases hr.eq_or_lt with he|he
    · simp [← he]
    rw [abs_div,abs_of_pos he]
    exact (div_le_one he).mpr ht
  have hv : r*u = j-O.focus := by
    rcases hr.eq_or_lt with he|he
    · have h := abs_nonpos_iff.mp (ht.trans he.ge)
      rw [← he,zero_mul,h]
    exact mul_div_cancel₀ _ he.ne'
  have hi := J.indexed hu (t := u) (by rw [sub_self,abs_zero]; exact J.error.1)
  rw [J.bias_eq,show J.δ = 0 by rfl,zero_add,abs_le] at hi
  refine ⟨J.index u,?_⟩
  have he : r*J.radius = r/((n+1:ℕ):ℝ) := mesh_step n r
  unfold a
  constructor <;> linarith only [he,hv,mul_le_mul_of_nonneg_left hi.1 hr,
    mul_le_mul_of_nonneg_left hi.2 hr]

theorem separated_settings (O : Optic) (hn : 0 < n) (hr : 0 ≤ r) :
    ∃ a : Fin (n+1) → ℝ, (∀ i, a i ∈ O.band r) ∧
      ∀ i j, i < j → 2*(r/n) ≤ a j-a i :=
  general_settings O.focus hn hr

theorem uncovered (hn : 0 < n) (hr : 0 ≤ r) (ha : O.band r ⊆ Icc O.lo O.hi)
    (hy : O.installed Y₀) :
    ∃ j ∈ O.band r, ∀ i, O.H.R/4*(r/n) ≤ O.gap j (Y₀ i) := by
  obtain ⟨a,h₁,h₂⟩ := O.separated_settings hn hr
  by_contra! h
  choose i hi using fun k => h (a k) (h₁ k)
  obtain ⟨b,t,ht⟩ : ∃ b t, b < t ∧ i b = i t := by
    obtain ⟨b,t,hb,ht⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
    rcases lt_or_gt_of_ne hb with hl|hl
    · exact ⟨b,t,hl,ht⟩
    exact ⟨t,b,hl,ht.symm⟩
  have hbt := h₂ b t ht.1
  have hl := offset_move (ha (h₁ b)) (ha (h₁ t)) (sub_nonneg.mp
    (le_trans (by positivity) hbt)) (hy (i t))
  have hb := hi b
  rw [ht.2] at hb
  have hu := hi t
  unfold gap at hb hu
  unfold offset at hl
  linarith only [hl,(abs_lt.mp hb).1,(abs_lt.mp hu).2,
    mul_le_mul_of_nonneg_left hbt O.H.span.le]

end Fusion.Geometry.Optic
