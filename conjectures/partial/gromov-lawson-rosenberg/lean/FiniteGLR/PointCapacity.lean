module

public import FiniteGLR.BoxIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

theorem small_bump : ∃ f : Profile, Smooth f ∧ Small f ∧ Flat f 1 := by
  let c : ContDiffBump (0 : ℝ × ℝ) := ⟨1/4,1/2, by norm_num, by norm_num⟩
  refine ⟨fun t θ => c (t,θ), c.contDiff, ?_, 1/4, by norm_num, ?_⟩
  · intro t θ h
    apply c.zero_of_le_dist
    simpa [c, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using h.le
  · intro t θ h
    apply c.one_of_mem_closedBall
    simpa [c, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using h.le

theorem grad_add (hf : Smooth f) (hg : Smooth g)
    (h : ∀ t θ, gradSq f t θ = 0 ∨ gradSq g t θ = 0) :
    gradSq (fun t θ => f t θ + g t θ) = fun t θ => gradSq f t θ + gradSq g t θ := by
  have ha : Smooth (fun t θ => f t θ + g t θ) := ContDiff.add hf hg
  funext t θ
  have hx := (smooth_dx ha t θ).unique ((smooth_dx hf t θ).add (smooth_dx hg t θ))
  have hy := (smooth_dy ha t θ).unique ((smooth_dy hf t θ).add (smooth_dy hg t θ))
  have he (v : Profile) (hv : gradSq v t θ = 0) : dx v t θ = 0 ∧ dy v t θ = 0 := by
    unfold gradSq at hv
    constructor <;> nlinarith [sq_nonneg (dx v t θ), sq_nonneg (dy v t θ)]
  rcases h t θ with h|h <;> obtain ⟨h₁,h₂⟩ := he _ h <;> simp [gradSq,hx,hy,h₁,h₂]

theorem layers (hf : Smooth f) (hs : Small f) (hp : Flat f 1) (n : ℕ) :
    ∃ g : Profile, Smooth g ∧ Small g ∧ Flat g n ∧
      ∀ T : ℝ, 1 ≤ T → box T (gradSq g) = n * box 1 (gradSq f) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, contDiff_const, fun _ _ _ => rfl, ⟨1,one_pos,fun _ _ _ => by simp⟩,?_⟩
    intro T _
    simp [box, gradSq, dx, dy, Function.uncurry_def]
  | succ n ih =>
    obtain ⟨g,hg,hsg,⟨ε,hε,he⟩,hE⟩ := ih
    obtain ⟨δ,hδ,hd⟩ := hp
    let r := min ε 1
    have hr : 0 < r := lt_min hε one_pos
    have hu : r ≤ 1 := min_le_right _ _
    have hl : r ≤ ε := min_le_left _ _
    have hz (t θ : ℝ) (h : r / 2 < max |t| |θ|) : 1 / 2 < max |t/r| |θ/r| := by
      rw [abs_div, abs_div, abs_of_pos hr, max_div_div_right hr.le, lt_div_iff₀ hr]
      linarith
    have hdj (t θ : ℝ) : gradSq g t θ = 0 ∨ gradSq (shrink r f) t θ = 0 := by
      by_cases h : max |t| |θ| < ε
      · left
        refine zero_gradSq (c := n) ?_
        have hc : Continuous (fun x : ℝ × ℝ => max |x.1| |x.2|) :=
          continuous_fst.abs.max continuous_snd.abs
        exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun x hx => he x.1 x.2 hx
      · right
        rw [grad_shrink hf,hs.grad _ _ (hz _ _ (by linarith)),mul_zero]
    refine ⟨fun t θ => g t θ + shrink r f t θ, ContDiff.add hg (smooth_shrink hf r), ?_,
      ⟨min ε (δ*r),lt_min hε (mul_pos hδ hr),?_⟩,?_⟩
    · intro t θ h
      dsimp only
      rw [hsg t θ h, shrink, hs _ _ (hz _ _ (by linarith)),add_zero]
    · intro t θ h
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
      dsimp only
      rw [he _ _ h₁, shrink, hd, Nat.cast_succ]
      rw [abs_div, abs_div, abs_of_pos hr, max_div_div_right hr.le, div_lt_iff₀ hr]
      exact h₂
    · intro T hT
      rw [grad_add hg (smooth_shrink hf r) hdj,
        box_add _ (joint_gradSq hg) (joint_gradSq (smooth_shrink hf r)),
        hE T hT, shrink_energy hf hs hr hu hT, Nat.cast_succ]
      ring

structure Cutoff (f : Profile) : Prop where
  smooth : Smooth f
  near : Flat f 0
  far : ∀ t θ, 1 / 2 < max |t| |θ| → f t θ = 1

theorem Cutoff.outside (hf : Cutoff f) {t θ : ℝ} (h : 1 / 2 < max |t| |θ|) :
    Function.uncurry f =ᶠ[𝓝 (t,θ)] fun _ => 1 := by
  have hc : Continuous (fun x : ℝ × ℝ => max |x.1| |x.2|) := continuous_fst.abs.max continuous_snd.abs
  exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun x hx => hf.far x.1 x.2 hx

theorem Cutoff.small (hf : Cutoff f) : Small (gradSq f) :=
  fun _ _ h => zero_gradSq (hf.outside h)

theorem point_capacity {b : ℝ} (hb : 0 < b) :
    ∃ v : Profile, Cutoff v ∧ ∀ T : ℝ, 1 ≤ T → box T (gradSq v) < b := by
  obtain ⟨f,hf,hs,hp⟩ := small_bump
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (box 1 (gradSq f) / b))
  obtain ⟨hn₀,hnb⟩ := max_lt_iff.mp hn
  obtain ⟨g,hg,hs',⟨ε,hε,he⟩,hE⟩ := layers hf hs hp n
  let v : Profile := fun t θ => 1 - g t θ / n
  have hv : Smooth v := contDiff_const.sub (ContDiff.div_const hg _)
  have heq : gradSq v = fun t θ => (1 / (n : ℝ)^2) * gradSq g t θ := by
    funext t θ
    have hx := (smooth_dx hv t θ).unique (((smooth_dx hg t θ).div_const n).const_sub 1)
    have hy := (smooth_dy hv t θ).unique (((smooth_dy hg t θ).div_const n).const_sub 1)
    rw [gradSq,hx,hy,gradSq]
    ring
  refine ⟨v,⟨hv,⟨ε,hε,?_⟩,?_⟩,?_⟩
  · intro t θ h
    simp [v,he t θ h,div_self hn₀.ne']
  · intro t θ h
    simp [v,hs' t θ h]
  · intro T hT
    rw [heq,box_mul,hE _ hT,show 1 / (n : ℝ)^2 * ((n : ℝ) * box 1 (gradSq f)) =
      box 1 (gradSq f) / n by field_simp]
    rw [div_lt_iff₀ hn₀, mul_comm b]
    exact (div_lt_iff₀ hb).mp hnb

end FiniteGLR.Collar.Bipolar
end
