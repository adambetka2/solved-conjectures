module

public import Fusion.Transport.AngularChart

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

def poses (B : FlightBox) : Set Pose :=
  (Icc 0 (1/(2*(B.R+B.Q))) ×ˢ Icc 0 1) ×ˢ Icc (-B.Q) B.Q ×ˢ Icc (-B.R) B.R

theorem poses_compact (B : FlightBox) : IsCompact (poses B) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

theorem poses_convex (B : FlightBox) : Convex ℝ (poses B) :=
  ((convex_Icc _ _).prod (convex_Icc _ _)).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem pose_mem (hb : B.contains S k θ) (hm : 0 < S.m) (hs : S.m ≤ 1) :
    pose S k ∈ poses B := by
  have hw := S.thickness
  have hp := S.width
  have hk := hb.2.2.2.1
  have hc := hk.2.1
  rw [hb.1,hb.2.1] at hc
  refine ⟨⟨⟨hk.1.le,?_⟩,hm.le,hs⟩,abs_le.mp ?_,abs_le.mp ?_⟩
  · rw [le_div_iff₀ (mul_pos (by norm_num) (add_pos B.span B.depth))]
    change k*(2*(B.R+B.Q)) ≤ 1
    linarith only [hc]
  · change |S.c| ≤ B.Q
    rw [← hb.2.1]
    exact (le_add_of_nonneg_right (by positivity)).trans S.insideY
  · change |S.d| ≤ B.R
    linarith only [hw,hp,S.insideX,hb.1]

theorem chart_range (hb : B.contains S k θ) (hx : x ∈ Source.chartInterval S) :
    x ∈ Icc (-B.R) B.R :=
  abs_le.mp ((S.in_cell (Source.inside_iff.mp hx)).1.trans_eq hb.1)

theorem joint_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun o => deriv (f o)) := by
  have hg : ContDiff ℝ 2 (Function.uncurry fun q : E × ℝ => f q.1) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hg.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) le_rfl

theorem launch_rates (B : FlightBox) {f : Pose → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ∃ C : ℝ, 0 < C ∧ ∀ o ∈ poses B, ∀ x ∈ Icc (-B.R) B.R,
      |deriv (f o) x| ≤ C ∧ |deriv (deriv (f o)) x| ≤ C := by
  have hh := joint_derivative hf
  have hg : ContDiff ℝ 1 (Function.uncurry fun q : Pose × ℝ => deriv (f q.1)) :=
    hh.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd : Continuous (fun q : Pose × ℝ => deriv (deriv (f q.1)) q.2) :=
    (hg.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) (n := 0) (by simp)).continuous
  have hk : IsCompact (poses B ×ˢ Icc (-B.R) B.R) := (poses_compact B).prod isCompact_Icc
  obtain ⟨C,h⟩ := hk.bddAbove_image (hh.continuous.abs.max hd.abs).continuousOn
  refine ⟨max 1 C,lt_max_of_lt_left one_pos,fun o ho x hx => max_le_iff.mp ?_⟩
  have hz : (o,x) ∈ poses B ×ˢ Icc (-B.R) B.R := ⟨ho,hx⟩
  exact le_max_of_le_right (h (mem_image_of_mem _ hz))

theorem track_rates (B : FlightBox) (S : Cell) (k e r x : ℝ) :
    deriv (track B S k e r) x =
      deriv (sampleLabel S k) x+r*deriv (extent B e (pose S k)) x ∧
    deriv (deriv (track B S k e r)) x =
      deriv (deriv (sampleLabel S k)) x+r*deriv (deriv (extent B e (pose S k))) x := by
  have hc := label_smooth S k
  have hd := extent_reg B e (pose S k)
  have he : deriv (track B S k e r) = fun t =>
      deriv (sampleLabel S k) t+r*deriv (extent B e (pose S k)) t :=
    funext fun t => ((hc.differentiable (by decide) t).hasDerivAt.add
      ((hd.differentiable (by decide) t).hasDerivAt.const_mul r)).deriv
  rw [he]
  exact ⟨rfl,(((deriv_smooth hc).differentiable one_ne_zero x).hasDerivAt.add
    (((deriv_smooth hd).differentiable one_ne_zero x).hasDerivAt.const_mul r)).deriv⟩

structure Track (B : FlightBox) (S : Cell) (k e r m₀ s₀ : ℝ) : Prop where
  span : S.R = B.R
  aperture : 0 < S.w
  tilt : 0 < m₀
  level : 0 < s₀
  shape : ∀ x ∈ Source.chartInterval S,
    (-3 ≤ deriv (deriv (track B S k e r)) x ∧ deriv (deriv (track B S k e r)) x ≤ -m₀) ∧
    (separated S k s₀ → s₀/2 ≤ |deriv (track B S k e r) x|)

theorem track_control (B : FlightBox) (e : ℝ) (hm : 0 < m₀) (hs : 0 < s₀) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ (S : Cell) (k θ β u : ℝ),
      B.contains S k θ → m₀ ≤ S.m → S.m ≤ 1 → 0 < S.w → β₀ ≤ β → |u| ≤ B.Ω →
      Track B S k e (u/β) m₀ s₀ := by
  obtain ⟨C,hC,h⟩ := launch_rates B (extent_smooth B e)
  let ε := min m₀ (s₀/2)
  have he : 0 < ε := lt_min hm (by positivity)
  refine ⟨max 1 (B.Ω*C/ε),le_max_left _ _,?_⟩
  intro S k θ β u hb hm' hs' hw hβ hu
  have hp := hm.trans_le hm'
  have hl := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  have hr : |u/β| *C ≤ ε := by
    rw [abs_div,abs_of_pos hl,div_mul_eq_mul_div,div_le_iff₀ hl,mul_comm ε]
    exact (mul_le_mul_of_nonneg_right hu hC.le).trans
      ((div_le_iff₀ he).mp ((le_max_right _ _).trans hβ))
  refine ⟨hb.1,hw,hm,hs,?_⟩
  intro x hx
  obtain ⟨hv,ha⟩ := h _ (pose_mem hb hp hs') x (chart_range hb hx)
  obtain ⟨hq,hj⟩ := track_rates B S k e (u/β) x
  rw [hq,hj]
  have hi := (mul_le_mul_of_nonneg_left ha (abs_nonneg (u/β))).trans hr
  rw [← abs_mul,abs_le] at hi
  obtain ⟨hd,hf⟩ := sample_rates hb.2.2.2.1.1 hp hs' x
  constructor
  · have he₁ : ε ≤ m₀ := min_le_left _ _
    constructor <;> linarith only [he₁,hd,hf,hi,hm',hs']
  intro hz
  have ht := (mul_le_mul_of_nonneg_left hv (abs_nonneg (u/β))).trans hr
  rw [← abs_mul] at ht
  have hz' := abs_sub (deriv (sampleLabel S k) x+u/β*deriv (extent B e (pose S k)) x)
    (u/β*deriv (extent B e (pose S k)) x)
  rw [add_sub_cancel_right] at hz'
  linarith only [ht,hz x hx,hz',show ε ≤ s₀/2 from min_le_right _ _]

end Angular

end Fusion.Transport
