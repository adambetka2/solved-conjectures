module

public import Fusion.Geometry.FlightRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test}

def budget (B : FlightBox) (P : PathProfile) (z : Parameters) : ℝ :=
  let u := P z.1
  let t := orbit z.2.1 z.2.2 u
  |deriv (deriv t) 0| + 5*|deriv t 0| + B.K^2*|perpendicular z.1.1 u z.2.1 z.2.2| +
    B.Ω*|fderiv ℝ u z.2 (z.2.2,z.2.1)| + |u z.2|

theorem budget_continuous (B : FlightBox) (hp : ContDiff ℝ 2 (Function.uncurry P)) :
    Continuous (budget B P) := by
  have ht : ContDiff ℝ 2 (Function.uncurry fun z : Parameters => orbit z.2.1 z.2.2 (P z.1)) :=
    hp.comp (contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.mul contDiff_snd.exp).prodMk
      (contDiff_fst.snd.snd.mul contDiff_snd.neg.exp)))
  obtain ⟨h₁,h₂⟩ := derivatives_at_zero ht
  have hc : Continuous (fun z : Parameters => perpendicular z.1.1 (P z.1) z.2.1 z.2.2) :=
    perpendicular_continuous (f := fun z : Parameters => P z.1) (k := fun z => z.1.1)
      (hp.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd.fst contDiff_snd.snd
      continuous_fst.fst
  have hg : ContDiff ℝ 2 (Function.uncurry fun z : Parameters => P z.1) :=
    hp.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have he : Continuous (fun z : Parameters => fderiv ℝ (P z.1) z.2 (z.2.2,z.2.1)) :=
    (hg.fderiv_apply contDiff_snd (contDiff_snd.snd.prodMk contDiff_snd.fst)
      (n := 1) le_rfl).continuous
  exact (((h₂.abs.add (continuous_const.mul h₁.abs)).add (continuous_const.mul hc.abs)).add
    (continuous_const.mul he.abs)).add hp.continuous.abs

theorem domain_mem (hb : B.contains c k θ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    ((k,θ),(x,y)) ∈ domain B.R B.Q B.Θ := by
  obtain ⟨hr,hq,_,ha,hθ,_⟩ := hb
  rw [← hr,← hq]
  exact ⟨⟨⟨ha.1.le,(le_div_iff₀ (add_pos c.span c.depth)).mpr ha.2.1⟩,ha.2.2.1,hθ⟩,
    abs_le.mp hx,abs_le.mp hy⟩

theorem budget_limit (B : FlightBox) (hp : ContDiff ℝ 2 (Function.uncurry P)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ domain B.R B.Q B.Θ, budget B P z ≤ C := by
  have hc : IsCompact (domain B.R B.Q B.Θ) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,h⟩ := hc.bddAbove_image (budget_continuous B hp).continuousOn
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),
    fun _ hz => (h (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

theorem budget_value (B : FlightBox) (P : PathProfile) (z : Parameters) :
    |P z.1 z.2| ≤ budget B P z := by
  have := B.drive
  unfold budget
  exact le_add_of_nonneg_left (by positivity)

theorem budget_slow (hb : B.contains c k θ) (hw : |ω| ≤ B.Ω)
    (hu : ContDiff ℝ 2 (P (k,θ))) (z : Rect c) :
    |moving k θ (swirl c k θ 1 0 ω) (P (k,θ)) z| ≤ budget B P ((k,θ),point z) := by
  obtain ⟨_,_,ha,hv,ht,_⟩ := hb
  have he : swirl c k θ 1 0 ω z =
      (ω*Island.gain k θ z.1 z.2) • (z.2.val,z.1.val) := by
    rw [swirl_form]
    ext <;> simp only [Prod.smul_mk,smul_eq_mul] <;> ring
  have hh : |heightSq k z.1 z.2*strength k θ z.1 z.2| ≤ 1 := by
    obtain ⟨hh,hp,_,hr⟩ := metric_range hv.1.le hv.2.1 hv.2.2.1
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
    have h₀ : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hp
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left h₀.le
      (height_range hv.1.le hv.2.1 (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).2).trans hr
  have hg : |ω*Island.gain k θ z.1 z.2| ≤ B.Ω := by
    rw [abs_mul,abs_of_pos (gain_pos hv z)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gain_range hv z).2).trans hw
  rw [moving,Drive.drift_operator _ (hu.differentiable (by decide)),he,map_smul,smul_eq_mul,
    generator,Island.parallel]
  simp only [budget,point]
  refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hh
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (shear_rate hv ht z).2 (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.layer.le ha 2) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)

end Fusion.Geometry.Flight
