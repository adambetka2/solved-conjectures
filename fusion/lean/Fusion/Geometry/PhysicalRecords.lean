module

public import Fusion.Geometry.PlateRun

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

theorem realize : realizable := by
  intro R p α b w Δ hr ha hb hw hw' hΔ
  have hn := ha.1
  let H : Bench := ⟨R,8*R,α/√(1+(1/4:ℝ)^2),p,hr,by positivity,by positivity⟩
  have he : layer H.a₀ (1/4) = α := div_mul_cancel₀ _ (by positivity)
  have hh : H.ready := by
    refine ⟨he.trans_le ha.2,?_⟩
    change 1/((8*R)^2*(1+(1/4:ℝ)^2))*R^2 ≤ 1/40
    field_simp
    norm_num
  have hk : 0 < H.K := by change 0 < 1/(50*R); positivity
  exact ⟨⟨H,H.K,b,w,Δ,1,1,1,hh,⟨hk,le_rfl⟩,hb,(hb.trans_le hw).le,
    by change w+b ≤ R/128; linarith,hΔ.1,hΔ.2,zero_lt_one,zero_lt_one,zero_lt_one⟩,
    rfl,rfl,he,rfl,rfl,rfl⟩

theorem nominal_trace (hj : j ∈ Icc O.lo O.hi) (hb : 0 < β) (hV : 0 ≤ V) (ω : ℝ) :
    ∃ H, O.traceAt j V ω (1/β) O.linear H := by
  obtain ⟨c,hc⟩ := assembled hj
  obtain ⟨F,P,hf,hp⟩ := Rig.physical_record (ready hj hc) abs_one hV ω
  refine ⟨heat P.up O.linear,?_,c,hc,F,hf,P.up,hp.2.2.1.1,rfl⟩
  obtain ⟨hg,hl,hu,_⟩ := O.uniform_grade
  exact ⟨hg,hl,hu,fun _ _ => by rw [sub_self,abs_zero]; positivity⟩

theorem record_range (hr : 1024*O.H.R*r ≤ O.w^2) (hb : 0 < β) (hg : β ≤ γ) (Ω : ℝ) :
    O.traces Ω r β γ := by
  have hm : O.band r ⊆ Icc O.lo O.hi := fun _ h => near_range (band_width hr h)
  exact ⟨hm,fun _ hj ω _ => ⟨nominal_trace (hm hj) hb hb.le ω,
    nominal_trace (hm hj) hb (hb.le.trans hg) ω⟩⟩

theorem crest_cap (hj : j ∈ Icc O.lo O.hi) : |O.crest j| ≤ O.H.R^2 := by
  obtain ⟨x,hx,he⟩ := (O.crest_at j).1
  obtain ⟨c,hc⟩ := assembled hj
  rw [← he,← inlet_match hc]
  apply raw_cap hj hc
  rw [add_sub_cancel_left,(geometry hc).2.2.2.1,(geometry hc).2.2.2.2.1]
  exact abs_le.mpr hx

theorem gap_bound (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) :
    O.gap j y ≤ 30*O.H.R^2 := by
  let x := O.foot j (O.crest j)
  have hx : x ∈ O.extent := foot_mem hj _
  have he : O.plate j x = O.crest j := foot_exact hj (crest_cap hj)
  rw [gap,← he,abs_le]
  have hr := O.H.span
  rcases le_total x y with h|h
  · have hh := plate_step hj hx hy h
    constructor <;> linarith only [hh.2,mul_nonneg hr.le (sub_nonneg.mpr h),hh.1,
      mul_le_mul_of_nonneg_right hx.1 hr.le,mul_le_mul_of_nonneg_right hy.2 hr.le,sq_nonneg O.H.R]
  have hh := plate_step hj hy hx h
  constructor <;> linarith only [hh.2,mul_nonneg hr.le (sub_nonneg.mpr h),hh.1,
    mul_le_mul_of_nonneg_right hy.1 hr.le,mul_le_mul_of_nonneg_right hx.2 hr.le,sq_nonneg O.H.R]

end Fusion.Geometry.Optic
