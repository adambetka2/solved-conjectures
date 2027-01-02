module

public import Fusion.Transport.AxisSource

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Interior

variable {S : Cell} {K : Coefficients S} {F : Flux S} {ρ θ ξ η r s R x y : ℝ}

theorem depth_floor (hθ : 0 ≤ θ) (hr : 0 < R) (hx : 0 < |x|) (h : |x|+r ≤ R)
    (hu : |x| ≤ R) (y : ℝ) : r/R ≤ crossing θ R y x := by
  have hp := log_le_sub_one_of_pos (div_pos hx hr)
  rw [log_div hx.ne' hr.ne',log_abs] at hp
  have he : 0 ≤ 1 - x^2/R^2 :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hr)).mpr
      (sq_le_sq.mpr (hu.trans (le_abs_self _))))
  have hh : |x|/R+r/R ≤ 1 := by rw [← add_div,div_le_one hr]; exact h
  rw [crossing]
  linarith only [hp,hh,show 0 ≤ θ*(1-x^2/R^2)*(y^2+R^2) by positivity]

theorem length_bound (S : Cell) (hθ : 0 ≤ θ) (hξ : 0 < ξ) (hη : 0 < η) (hx : ξ ≤ |x|)
    (hy : η ≤ |y|) : resistance θ S.R S.Q (x*y) ≤ S.lengthCap θ ξ η := by
  have he : ξ*η ≤ |x*y| := by rw [abs_mul]; exact mul_le_mul hx hy hη.le (hξ.le.trans hx)
  have hl := log_le_log (mul_pos hξ hη) he
  rw [log_abs] at hl
  have hv := mul_le_of_le_one_right (by positivity : 0 ≤ θ*(S.R^2+S.Q^2))
    (sub_le_self 1 (by positivity : 0 ≤ (x*y)^2/(S.R*S.Q)^2))
  rw [resistance,Cell.lengthCap,Cell.diameterSq]
  linarith only [hl,hv]

theorem share_margin (S : Cell) (hθ : 0 ≤ θ) (hξ : 0 < ξ) (hη : 0 < η) (hr : 0 < r)
    (hs : 0 < s) (hx : ξ ≤ |x|) (hx' : |x|+r ≤ S.R) (hy : η ≤ |y|) (hy' : |y|+s ≤ S.Q) :
    (s/S.Q)/S.lengthCap θ ξ η ≤ share θ S.R S.Q 0 x y ∧
    share θ S.R S.Q 0 x y ≤ 1 - (r/S.R)/S.lengthCap θ ξ η := by
  have he := hξ.trans_le hx
  have hf := hη.trans_le hy
  have ht : 0 < |x*y| := by rw [abs_mul]; exact mul_pos he hf
  have h₁ : |x| < S.R := by linarith
  have h₂ : |y| < S.Q := by linarith
  have hu : |x*y| < S.R*S.Q := by
    rw [abs_mul]
    exact (mul_lt_mul_of_pos_right h₁ hf).trans (mul_lt_mul_of_pos_left h₂ S.span)
  have hl := resistance_pos hθ ht hu
  have hd := length_bound S hθ hξ hη hx hy
  have hp := depth_floor hθ S.depth hf hy' h₂.le x
  have hq := depth_floor hθ S.span he hx' h₁.le y
  have hs' := resistance_split θ S.span S.depth (abs_pos.mp he) (abs_pos.mp hf)
  rw [share,ite_eq_left ⟨ht,hu,Or.inl rfl⟩]
  constructor
  · exact (div_le_div_of_nonneg_left (div_nonneg hs.le S.depth.le) hl hd).trans
      (div_le_div_of_nonneg_right hp hl.le)
  · have hh := (div_le_div_of_nonneg_left (div_nonneg hr.le S.span.le) hl hd).trans
      (div_le_div_of_nonneg_right hq hl.le)
    rw [le_sub_iff_add_le]
    refine (add_le_add_right hh _).trans ?_
    rw [← add_div, ← hs',div_self hl.ne']

theorem reference_margin (S : Cell) (hθ : 0 ≤ θ) (hξ : 0 < ξ) (hη : 0 < η)
    (hr : 0 < r) (hs : 0 < s) (hu : S.region ξ η r s) :
    (s/S.Q)/S.lengthCap θ ξ η ≤ S.reference θ 0 ∧
    S.reference θ 0 ≤ 1-(r/S.R)/S.lengthCap θ ξ η := by
  have hh (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :=
    let h := hu x hx
    share_margin S hθ hξ hη hr hs h.1 h.2.1 h.2.2.1 h.2.2.2
  have hd : |S.d-S.d| ≤ S.w+S.b := by
    rw [sub_self,abs_zero]
    exact add_nonneg S.thickness S.width.le
  have hx := hu S.d hd
  have hp : 0 < |S.d*S.sourceY S.d| := by
    rw [abs_mul]
    exact mul_pos (hξ.trans_le hx.1) (hη.trans_le hx.2.2.1)
  have ht : |S.d*S.sourceY S.d| < S.R*S.Q := by
    rw [abs_mul]
    exact (mul_lt_mul_of_pos_right (show |S.d| < S.R by linarith [hx.2.1])
      (hη.trans_le hx.2.2.1)).trans (mul_lt_mul_of_pos_left (by linarith [hx.2.2.2]) S.span)
  have hl := (resistance_pos hθ hp ht).trans_le (length_bound S hθ hξ hη hx.1 hx.2.2.1)
  have hb (x : ℝ) (h : |x-S.d| ≤ S.w+S.b) :=
    share_range hθ S.span S.depth 0 (S.in_cell h).1 (S.in_cell h).2
  have hv := S.reference_measurable θ 0
  have hd' := S.incident_order (measurable_const (a := (s/S.Q)/S.lengthCap θ ξ η)) hv
    (fun x h => ⟨div_nonneg (div_nonneg hs.le S.depth.le) hl.le,(hh x h).1,(hb x h).2⟩)
  have hu' := S.incident_order hv (measurable_const (a := 1-(r/S.R)/S.lengthCap θ ξ η))
    (fun x h => ⟨(hb x h).1,(hh x h).2,sub_le_self _ (div_nonneg (div_nonneg hr.le S.span.le) hl.le)⟩)
  rw [S.incident_const] at hd' hu'
  exact ⟨hd'.2.1,hu'.2.1⟩

end Interior

theorem interior_power : InteriorTarget := by
  intro S K F θ ξ η r s ρ hθ hk hs hξ hη hr hq hu hρ hρ' hl hc
  have he := Interior.reference_margin S hθ hξ hη hr hq hu
  have ht := continuous_id.mul S.source_continuous
  have h₁ : S.labelMass ρ = 0 := by
    refine (S.incident_congr (f := fun x => lowLabel ρ (x*S.sourceY x))
      ((lowLabel_cont _).comp ht) (continuous_const (y := 0)) ?_).trans (S.incident_const 0)
    intro x hx
    obtain ⟨hp,_,hv,_⟩ := hu x hx
    apply lowLabel_zero hρ
    rw [abs_mul]
    exact hl.trans (mul_le_mul hp hv hη.le (hξ.le.trans hp))
  have h₂ : S.cornerMass ρ = 0 := by
    refine (S.incident_congr (f := fun x => lowLabel ρ (S.R*S.Q - |x*S.sourceY x|))
      ((lowLabel_cont _).comp (continuous_const.sub ht.abs))
      (continuous_const (y := 0)) ?_).trans (S.incident_const 0)
    intro x hx
    apply lowLabel_zero hρ
    refine le_trans ?_ (le_abs_self _)
    rw [abs_mul]
    have hv := (hu x hx).2.1
    have hh := (S.in_cell hx).2
    linarith only [hc,mul_le_mul_of_nonneg_right hv S.depth.le,
      mul_le_mul_of_nonneg_left hh (abs_nonneg x)]
  have hp := Flux.collector_estimate hθ hk hs hρ hρ' (σ := 0) (Or.inr (Or.inr rfl))
  rw [h₁,h₂,zero_add,zero_add,abs_le] at hp
  have hb : F.observed 0 + F.escape = 1 := by
    rw [Flux.observed,ite_eq_left rfl]
    exact Flux.balance hs
  constructor <;> linarith only [he.1,he.2,hp.1,hp.2,hb]

end Fusion.Transport
