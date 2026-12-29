module

public import FiniteGLR.BoundaryFlux

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

variable {c C : ℝ}

structure Control (f : Profile) (c C : ℝ) : Prop where
  cutoff : Cutoff f
  floor : 0 < c
  upper : 0 < C
  bound : ∀ t θ, |f t θ| ≤ C
  lower : ∀ t θ, θ ∈ Icc (-π) π → f t θ ≠ 0 → c * (cosh t + 1) ≤ denom t θ

theorem Cutoff.control (hf : Cutoff f) : ∃ c C, Control f c C := by
  obtain ⟨ε,hε,he⟩ := hf.near
  let r := min ε 1
  have hr : 0 < r := lt_min hε one_pos
  have hr' : r ≤ π := (min_le_right _ _).trans pi_one.le
  have hm : 1 < cosh r := cosh_strict hr.ne'
  have hn : cos r < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hr' hr
  let c := min ((cosh r - 1) / (cosh r + 1)) ((1 - cos r) / 2)
  have hc : 0 < c := lt_min (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by norm_num))
  have hl : c * (cosh r + 1) ≤ cosh r - 1 :=
    (le_div_iff₀ (by linarith : 0 < cosh r + 1)).mp (min_le_left _ _)
  have hu : c ≤ 1 := by
    exact (min_le_left _ _).trans ((div_le_iff₀ (by linarith : 0 < cosh r + 1)).mpr (by linarith))
  have hh : c * 2 ≤ 1 - cos r :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (min_le_right _ _)
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (ContDiff.continuous hf.smooth).continuousOn
  refine ⟨c,max A 1,hf,hc,lt_of_lt_of_le one_pos (le_max_right _ _),?_,?_⟩
  · intro t θ
    by_cases h : 1 / 2 < max |t| |θ|
    · rw [hf.far _ _ h, abs_one]
      exact le_max_right _ _
    · have h' := max_le_iff.mp ((not_lt.mp h).trans (by norm_num : (1:ℝ) / 2 ≤ 1))
      exact le_trans (hA (t,θ) ⟨abs_le.mp h'.1,abs_le.mp h'.2⟩) (le_max_left _ _)
  · intro t θ hθ ht
    have hn' : r ≤ max |t| |θ| :=
      le_of_not_gt fun h => ht (he _ _ (h.trans_le (min_le_left _ _)))
    rw [denom]
    rcases le_max_iff.mp hn' with h|h
    · have h' := cosh_le_cosh.mpr (show |r| ≤ |t| by rwa [abs_of_pos hr])
      nlinarith [cos_le_one θ]
    · have h' := cos_le_cos_of_nonneg_of_le_pi hr.le (abs_le.mpr hθ) h
      rw [cos_abs] at h'
      nlinarith [one_le_cosh t]

theorem location_bound (ha : 0 < a) (hc : 0 < c) (h : c * (cosh t + 1) ≤ denom t θ) :
    ‖location a t θ‖ ≤ a / c := by
  have ht := cosh_pos t
  have hh : 0 < denom t θ := lt_of_lt_of_le (by positivity) h
  have hs : 0 < scale a t θ := div_pos ha hh
  calc
    _ ≤ _ := norm_sub_le _ _
    _ = scale a t θ * (|sinh t| + |sin θ|) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hs,mul_add]
    _ ≤ scale a t θ * (cosh t + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (abs_sinh_lt_cosh _).le (abs_sin_le_one _)) hs.le
    _ ≤ _ := by
      rw [scale]
      field_simp
      linarith

theorem focus_lt (hd : 0 < d) (T : ℝ) : focus d T < d :=
  mul_lt_of_lt_one_right hd (tanh_lt_one _)

theorem Control.inside (hf : Control f c C) (hT : 1 ≤ T) (hd : 0 < d) (h : d < c) :
    Inside d T (trial f) := by
  intro t _ θ hθ hx
  by_cases hv : f t θ = 0
  · simp [trial,hv]
  · have hh := location_bound (focus_pos hd (show 0 < T by linarith)) hf.floor (hf.lower t θ hθ hv)
    exact False.elim ((not_le.mpr ((div_lt_one hf.floor).mpr ((focus_lt hd T).trans h)))
      (hx.trans hh))

def boundedDensity (f : Profile) (a c : ℝ) : Profile := fun t θ =>
  (a / max (denom t θ) (c * (cosh t + 1))) ^ 2 * (base t ^ 2 * f t θ ^ 2)

theorem bounded_pos (hc : 0 < c) (t θ : ℝ) :
    0 < max (denom t θ) (c * (cosh t + 1)) :=
  lt_of_lt_of_le (mul_pos hc (by linarith [cosh_pos t])) (le_max_right _ _)

theorem Control.joint (hf : Control f c C) (a : ℝ) : Joint (boundedDensity f a c) := by
  have hc : Continuous (fun x : ℝ × ℝ => f x.1 x.2) := ContDiff.continuous hf.cutoff.smooth
  have hd : Continuous (fun x : ℝ × ℝ => a /
      max (denom x.1 x.2) (c * (cosh x.1 + 1))) := by
    refine continuous_const.div ?_ fun x => (bounded_pos hf.floor x.1 x.2).ne'
    unfold denom
    fun_prop
  unfold Joint
  simp only [Function.uncurry_def, boundedDensity]
  exact (hd.pow 2).mul (((continuous_base.comp continuous_fst).pow 2).mul (hc.pow 2))

theorem Control.volume_eq (hf : Control f c C) (d T : ℝ) :
    volumeMass d T (trial f) = box T (boundedDensity f (focus d T) c) := by
  unfold volumeMass box
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (neg_le_self pi_pos.le)] at hθ
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [norm_trial,boundedDensity]
  by_cases hv : f t θ = 0
  · simp [hv]
  · rw [max_eq_left (hf.lower t θ hθ hv)]
    rfl

theorem integral_strict {v : ℝ → ℝ} (hv : Continuous v) (ht : 0 < t)
    (hn : ∀ x, 0 ≤ v x) (hp : 0 < v t) : 0 < ∫ s in -t..t, v s := by
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (neg_lt_self ht) (continuousOn_const (c := (0 : ℝ))) hv.continuousOn
    (fun x _ => hn x) ⟨t,⟨neg_le_self ht.le,le_rfl⟩,hp⟩
  simpa using hh

theorem Control.volume_pos (hf : Control f c C) (hd : 0 < d) (hT : 1 ≤ T) :
    0 < volumeMass d T (trial f) := by
  have ht : 0 < T := by linarith
  have ha := focus_pos hd ht
  have hh := hf.joint (focus d T)
  have hn (t θ : ℝ) : 0 ≤ boundedDensity f (focus d T) c t θ :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hf.volume_eq]
  refine integral_strict (hh.inner T) pi_pos
    (fun θ => intervalIntegral.integral_nonneg_of_forall (neg_le_self ht.le) (fun t => hn t θ))
    (integral_strict (hh.left π) ht (fun t => hn t π) ?_)
  rw [boundedDensity,hf.cutoff.far T π ((show 1/2 < |T| by linarith [le_abs_self T]).trans_le
    (le_max_left _ _))]
  have hl := bounded_pos hf.floor T π
  have hb := base_pos T
  positivity

theorem Control.density_bound (hf : Control f c C) (ha : 0 < a) (t θ : ℝ) :
    boundedDensity f a c t θ ≤ (a ^ 2 * C ^ 2 / (2 * c ^ 2)) * (1 / (cosh t + 1)) := by
  have hc := hf.floor
  have hv := cosh_pos t
  have he : f t θ ^ 2 ≤ C ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf.bound t θ) 2
  rw [boundedDensity,base_sq]
  calc
    _ ≤ (a / (c * (cosh t + 1))) ^ 2 * ((cosh t + 1) / 2 * C ^ 2) := by
      exact mul_le_mul (pow_le_pow_left₀ (div_pos ha (bounded_pos hc _ _)).le
        (div_le_div_of_nonneg_left ha.le (by positivity) (le_max_right _ _)) 2)
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (sq_nonneg _)
    _ = _ := by field_simp

def decay : Profile := fun t _ => 1 / (cosh t + 1)

theorem joint_decay : Joint decay :=
  continuous_const.div ((continuous_cosh.comp continuous_fst).add continuous_const)
    (fun p => (show 0 < cosh p.1 + 1 by linarith [cosh_pos p.1]).ne')

theorem total_decay (T : ℝ) : box T decay ≤ 4 * π := by
  let F := fun t => sinh t / (cosh t + 1)
  have he (t : ℝ) : HasDerivAt F (1 / (cosh t + 1)) t := by
    have hc : 0 < cosh t + 1 := by linarith [cosh_pos t]
    have h := (hasDerivAt_sinh t).div ((hasDerivAt_cosh t).add_const 1) hc.ne'
    unfold F
    convert h using 1
    field_simp
    linarith [cosh_sq t]
  have hi (θ : ℝ) : (∫ t in -T..T, decay t θ) = F T - F (-T) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((joint_decay.left θ).intervalIntegrable _ _)
  have h₁ : F T ≤ 1 := (div_le_one (by linarith [cosh_pos T] : 0 < cosh T + 1)).mpr
    (by linarith [sinh_lt_cosh T])
  have h₂ : F (-T) = -F T := by simp [F,neg_div]
  unfold box
  simp_rw [hi]
  rw [intervalIntegral.integral_const,smul_eq_mul,h₂]
  nlinarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le]

theorem Control.volume_bound (hf : Control f c C) (hd : 0 < d) (hT : 1 ≤ T) :
    volumeMass d T (trial f) ≤ (d ^ 2 * C ^ 2 / (2 * c ^ 2)) * (4 * π) := by
  have ht : 0 < T := by linarith
  have ha := focus_pos hd ht
  rw [hf.volume_eq]
  refine le_trans (b := box T (fun t θ => (focus d T ^ 2 * C ^ 2 / (2 * c ^ 2)) * decay t θ))
    (box_mono ht.le (hf.joint _) (by
      simpa only [Joint, Function.uncurry_def, Pi.mul_def] using
        (continuous_const (y := focus d T ^ 2 * C ^ 2 / (2 * c ^ 2))).mul
          (show Continuous _ from joint_decay))
      (fun t _ θ _ => hf.density_bound ha t θ)) ?_
  rw [box_mul]
  refine (mul_le_mul_of_nonneg_left (total_decay T) (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha.le (focus_lt hd T).le 2) (sq_nonneg _)) (by positivity)

theorem Control.small_volume (hf : Control f c C) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ ∀ d : ℝ, 0 < d → d < δ → ∀ T : ℝ, 1 ≤ T →
      p * volumeMass d T (trial f) < π := by
  have hc := hf.floor
  have hC := hf.upper
  let δ := c / (2 * Real.sqrt p * C)
  refine ⟨min c δ,lt_min hc (by unfold δ; positivity),min_le_left _ _,?_⟩
  intro d hd hδ T hT
  have hs : d * (2 * Real.sqrt p * C) < c :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hδ).2
  have he := pow_lt_pow_left₀ hs (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hp.le] at he
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hf.volume_bound hd hT) hp.le) ?_
  field_simp
  nlinarith [sq_pos_of_pos hc]

theorem pair_escape : PairEscape := by
  have h : 0 < 4 * base 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (base_pos 1))
  obtain ⟨f,hf,he⟩ := point_capacity (div_pos pi_pos h)
  obtain ⟨c,C,hc⟩ := hf.control
  refine ⟨trial f,trial_test hf,?_⟩
  intro p hp
  obtain ⟨δ,hδ,hu,hv⟩ := hc.small_volume hp
  refine ⟨δ,hδ,?_⟩
  intro d hd hdδ T hT
  refine ⟨hc.inside hT hd (hdδ.trans_le hu),hc.volume_pos hd hT,?_⟩
  have hh : box T (weighted f) < π :=
    (small_weighted hf hT).trans_lt ((lt_div_iff₀' h).mp (he _ hT))
  rw [robin,trial_energy hf hT]
  linarith only [hh,hv _ hd hdδ T hT,edge_bound hf hT hd]

end FiniteGLR.Collar.Bipolar
end
