module

public import Fusion.Transport.BandMark

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate Set

variable {R Q Θ ρ x y k θ σ δ : ℝ} {S : Cell} {F : Flux S}

def markCost (R Q ρ σ : ℝ) (z : Parameters) : ℝ :=
  let u := test R Q ρ σ z.1.1 z.1.2
  |perpendicular z.1.1 u z.2.1 z.2.2| +
    |slopeCost z.1.1 u z.2.1 z.2.2| * (4/(R*Q)) +
    |Geometry.normSq z.1.1 z.2.1 z.2.2*u z.2| * (38/(R*Q)^2)

def stripCost (R Q ρ : ℝ) (z : Parameters) : ℝ :=
  max (markCost R Q ρ 1 z) (markCost R Q ρ (-1) z)

def peakStrip (R Q Θ ρ : ℝ) : ℝ :=
  max 0 (sSup (stripCost R Q ρ '' domain R Q Θ))

def allowance (R Q Θ ρ : ℝ) : ℝ := (2*peakStrip R Q Θ ρ/ρ)*occupationCap R Q Θ

def stripCharge (R Q Θ ρ : ℝ) : ℝ := allowance R Q Θ ρ + charge R Q Θ ρ

theorem regular_cost (R Q : ℝ) (f : Parameters → Test)
    (hu : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun z : Parameters =>
      |perpendicular z.1.1 (f z) z.2.1 z.2.2| +
        |slopeCost z.1.1 (f z) z.2.1 z.2.2| * (4/(R*Q)) +
        |Geometry.normSq z.1.1 z.2.1 z.2.2*f z z.2| * (38/(R*Q)^2)) := by
  have hv : Continuous (fun z => f z z.2) := hu.continuous.comp (continuous_id.prodMk continuous_snd)
  have hc : Continuous (fun z : Parameters => perpendicular z.1.1 (f z) z.2.1 z.2.2) :=
    perpendicular_continuous hu contDiff_snd.fst contDiff_snd.snd continuous_fst.fst
  have hd (i : ℝ) : ContDiff ℝ 2
      (Function.uncurry fun z : Parameters => diagonal z.2.1 z.2.2 i (f z)) :=
    hu.comp (contDiff_fst.prodMk ((contDiff_fst.snd.fst.add contDiff_snd).prodMk
      (contDiff_fst.snd.snd.add (contDiff_const.mul contDiff_snd))))
  have he (i : ℝ) := (derivatives_at_zero (hd i)).1
  have hh : Continuous (fun z : Parameters => slopeCost z.1.1 (f z) z.2.1 z.2.2) := by
    have hx : Continuous (fun z : Parameters => z.2.1) := continuous_snd.fst
    have hy : Continuous (fun z : Parameters => z.2.2) := continuous_snd.snd
    have hk : Continuous (fun z : Parameters => z.1.1) := continuous_fst.fst
    have hb := (hk.pow 2).mul ((hx.add hy).pow 2)
    exact (((hy.sub hx).mul (he (-1))).add
      (((continuous_const.sub hb).mul (hy.add hx)).mul (he 1))).sub
      (((continuous_const.mul (hk.pow 2)).mul ((hx.add hy).pow 2)).mul hv)
  have hn : Continuous (fun z : Parameters => Geometry.normSq z.1.1 z.2.1 z.2.2) := by
    unfold Geometry.normSq
    fun_prop
  exact (hc.abs.add (hh.abs.mul continuous_const)).add ((hn.mul hv).abs.mul continuous_const)

theorem mark_continuous (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (σ : ℝ) :
    Continuous (markCost R Q ρ σ) := by
  let f (z : Parameters) := test R Q ρ σ z.1.1 z.1.2
  have hu : ContDiff ℝ 2 (Function.uncurry f) :=
    fraction_smooth hr hq hρ σ contDiff_fst.fst.fst contDiff_fst.fst.snd
      contDiff_snd.fst contDiff_snd.snd
  exact regular_cost R Q f hu

theorem mark_bound (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (hk : 0 ≤ k)
    (hc : k*(R+Q) ≤ 1/2) (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hx : |x| ≤ R) (hy : |y| ≤ Q)
    (hs : σ = 1 ∨ σ = -1) : markCost R Q ρ σ ((k,θ),(x,y)) ≤ peakStrip R Q Θ ρ := by
  have hb : IsCompact (domain R Q Θ) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hz : ((k,θ),(x,y)) ∈ domain R Q Θ :=
    ⟨⟨⟨hk,(le_div_iff₀ (add_pos hr hq)).mpr hc⟩,hθ,ht⟩,abs_le.mp hx,abs_le.mp hy⟩
  have hd : Continuous (stripCost R Q ρ) :=
    (mark_continuous hr hq hρ _).max (mark_continuous hr hq hρ _)
  have hu : stripCost R Q ρ ((k,θ),(x,y)) ≤ peakStrip R Q Θ ρ :=
    (le_csSup (hb.bddAbove_image hd.continuousOn) (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  rcases hs with rfl | rfl
  · exact (max_le_iff.mp hu).1
  · exact (max_le_iff.mp hu).2

theorem span_scale (hq : 0 < Q) (hδ : 0 < δ) :
    1 ≤ (1+Q/δ)^2 ∧ Q/δ ≤ (1+Q/δ)^2 ∧ (Q/δ)^2 ≤ (1+Q/δ)^2 := by
  have he := div_pos hq hδ
  refine ⟨?_,?_,?_⟩ <;> linarith only [he,sq_nonneg (Q/δ)]

theorem rate_cost {U V W p q r : ℝ} (hr : 0 < R) (hq : 0 < Q) (hδ : 0 < δ)
    (hp : |p| ≤ 1) (hv : |q| ≤ 4*(1/(R*δ))) (hw : |r| ≤ 38*(1/(R*δ))^2) :
    |U*p + V*q + W*r| ≤ (|U| + |V| * (4/(R*Q)) + |W| * (38/(R*Q)^2))*(1+Q/δ)^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := span_scale hq hδ
  have hl : 4*(1/(R*δ)) = (4/(R*Q))*(Q/δ) := by field_simp
  have hu : 38*(1/(R*δ))^2 = (38/(R*Q)^2)*(Q/δ)^2 := by field_simp
  rw [hl] at hv
  rw [hu] at hw
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,add_mul,add_mul,mul_assoc |V|,mul_assoc |W|]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hp.trans h₀) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (abs_nonneg _))

theorem strip_nonnegative (R Q Θ : ℝ) (hρ : 0 < ρ) : 0 ≤ stripCharge R Q Θ ρ := by
  have h : 0 ≤ peakStrip R Q Θ ρ := le_max_left _ _
  refine add_nonneg ?_ (charge_nonnegative _ _ _ hρ)
  unfold allowance occupationCap
  positivity

end Island

end Fusion.Transport
