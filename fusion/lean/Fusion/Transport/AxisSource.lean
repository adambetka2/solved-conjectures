module

public import Fusion.Transport.Axis
public import Fusion.Transport.FixedGuide
public import Fusion.Geometry.Fringe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {θ β x y : ℝ} {n : ℕ}

theorem extended_range (hθ : 0 ≤ θ) (σ : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    0 ≤ extendedShare θ S.R S.Q σ x y ∧ extendedShare θ S.R S.Q σ x y ≤ 1 := by
  unfold extendedShare
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact share_range hθ S.span S.depth σ hx hy

namespace Cell

variable (S : Cell)

theorem extended_measurable (θ σ : ℝ) :
    Measurable fun x => extendedShare θ S.R S.Q σ x (S.sourceY x) := by
  have hs : MeasurableSet {x : ℝ | σ = 0 ∨ 0 < σ*x} := by
    by_cases hz : σ = 0
    · simp [hz]
    · simp only [hz, false_or]
      exact measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have he : MeasurableSet {x | S.sourceY x = 0} :=
    measurableSet_eq_fun S.source_continuous.measurable measurable_const
  have hx : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  exact Measurable.ite (he.inter (hx.inter hs)) measurable_const (S.reference_measurable θ σ)

theorem extended_bounds (hθ : 0 ≤ θ) (σ : ℝ) :
    0 ≤ S.extended θ σ ∧ S.extended θ σ ≤ 1 := by
  have hm := S.extended_measurable θ σ
  have hh := S.incident_order hm hm fun _ hx =>
    let h := extended_range (S := S) hθ σ (S.in_cell hx).1 (S.in_cell hx).2
    ⟨h.1, le_rfl, h.2⟩
  exact ⟨hh.1, hh.2.2⟩

theorem extended_compare (hθ : 0 ≤ θ) (σ : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x-S.d| ≤ S.w+S.b →
      f x ≤ extendedShare θ S.R S.Q σ x (S.sourceY x) ∧
      extendedShare θ S.R S.Q σ x (S.sourceY x) ≤ g x) :
    S.incident f ≤ S.extended θ σ ∧ S.extended θ σ ≤ S.incident g := by
  have hr (x : ℝ) (hx : |x - S.d| ≤ S.w + S.b) :=
    extended_range (S := S) hθ σ (S.in_cell hx).1 (S.in_cell hx).2
  exact S.incident_bracket (S.extended_measurable θ σ) hr hf hg h

theorem scale_bound (hw : S.scale β n) : β ≤ S.R := by
  rcases hw.2.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> linarith [S.insideX, abs_nonneg S.d, S.thickness, S.width]

theorem scale_width (hw : S.scale β n) {h k : ℝ} (he : 2*k ≤ β*h^n) :
    Geometry.labelWidth S h k := by
  rcases hw with ⟨_,hn,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact Or.inr ⟨hn,he⟩
  · exact Or.inl (by simpa using he)

theorem realized_guide (hθ : 0 ≤ θ) :
    ∃ (K : Coefficients S) (F : Flux S), K.guided θ ∧ K.V = 0 ∧ F.steady K := by
  rcases hθ.eq_or_lt with he | hp
  · subst θ
    let K : Coefficients S :=
      ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0,
        ⟨le_rfl,zero_lt_one⟩, le_rfl, le_rfl, fun _ => by simp⟩
    have hr : K.regular := ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
    obtain ⟨F,hs⟩ := realized_flux hr
    exact ⟨K,F,fun z => by simp [K],rfl,hs⟩
  have hg : 0 < 1 / √θ := by positivity
  obtain ⟨K,hn,_,_,hv,_⟩ := (exposure_bounds S _ hg).1
    (fun _ => 0) (fun _ => 0) 0 le_rfl (fun _ => by simp)
  have hk := Coefficients.guide_of_normalized hg hn
  rw [div_pow, one_pow, sq_sqrt hθ, one_div_one_div] at hk
  obtain ⟨F,hs⟩ := realized_flux (Coefficients.regular_of_normalized hg hn hv)
  exact ⟨K,F,hk,hv,hs⟩

end Cell

end Fusion.Transport
