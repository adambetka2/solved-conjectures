module

public import Fusion.Transport.LogLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

variable {S : Cell} {β x : ℝ} {n : ℕ}

theorem slice_level (hw : S.scale β n) {t : ℕ} (ht : β/2 * ((1/2:ℝ)^t)^n ≤ |x|)
    (hx : |x| ≤ S.R) : S.N - |angle S.a x| ≤ log (2*S.R/β) + (n:ℝ) * t := by
  have hb := hw.1
  have hr := S.span
  have hu : 0 < (1/2:ℝ)^t := by positivity
  have hv : 0 < β/2 * ((1/2:ℝ)^t)^n := by positivity
  have hp := hv.trans_le ht
  rw [← angle_abs S.layer]
  refine (angle_drop S.layer hp hx).trans ((log_le_log (by positivity)
    (div_le_div_of_nonneg_left hr.le hv ht)).trans ?_)
  rw [show S.R / (β/2 * ((1/2:ℝ)^t)^n) = (2*S.R/β) / ((1/2:ℝ)^t)^n by ring,
    log_div (by positivity) (by positivity), log_pow, log_pow, log_div one_ne_zero (by norm_num),
    log_one]
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (n:ℝ) * t)]

theorem slice_sum (hw : S.scale β n) (t : ℕ) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x, |x| ≤ S.R → min (S.N - |angle S.a x|) (log (2*S.R/β) + (n:ℝ)*t) ≤ f x) ∧
      S.incident f ≤ log (2*S.R/β) + 2*n*(1 - (1/2:ℝ)^t) := by
  induction t with
  | zero =>
    exact ⟨fun _ => log (2*S.R/β), continuous_const, fun _ _ => by simp,
      by rw [S.incident_const]; simp⟩
  | succ t ih =>
    obtain ⟨f,hf,hl,hi⟩ := ih
    let h : ℝ := (1/2:ℝ)^t
    let k := β/2 * h^n
    let r := k*S.Q/2
    let g := fun x => lowLabel r ((x-0)*S.Q)
    have hb := hw.1
    have hh : h ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by unfold h; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hk : 0 < k := by unfold k; have := hh.1; positivity
    have hr : 0 < r := half_pos (mul_pos hk S.depth)
    have hg : Continuous g := (lowLabel_cont r).comp
      ((continuous_id.sub continuous_const).mul continuous_const)
    have hv : S.incident g ≤ h := Geometry.Source.slice_mass S 0 hr hh
      hk (S.scale_width hw (by unfold k; exact le_of_eq (by ring))) (by unfold r; exact le_of_eq (by ring))
    refine ⟨fun x => f x + (n:ℝ)*g x,hf.add (continuous_const.mul hg),?_,?_⟩
    · intro x hx
      dsimp only
      specialize hl x hx
      rcases le_total k |x| with he | he
      · have hv' := slice_level (t := t) hw he hx
        rw [min_eq_left hv'] at hl
        exact (min_le_left _ _).trans (hl.trans (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (lowLabel_range _ _).1)))
      · have hn : (1:ℝ) ≤ n := by exact_mod_cast hw.2.1
        by_cases hsmall : |x| ≤ k/2
        · have he' : g x = 1 := by
            apply lowLabel_full hr
            rw [sub_zero,abs_mul,abs_of_pos S.depth]
            unfold r
            linarith only [mul_le_mul_of_nonneg_right hsmall S.depth.le]
          rw [he',mul_one,Nat.cast_succ]
          rcases le_total (S.N - |angle S.a x|) (log (2*S.R/β)+(n:ℝ)*t) with ht | ht
          · rw [min_eq_left ht] at hl
            exact (min_le_left _ _).trans (hl.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
          · rw [min_eq_right ht] at hl
            exact (min_le_right _ _).trans (by linarith)
        have hmid := lt_of_not_ge hsmall
        have hp : 0 < |x| := by linarith
        have hd : 2 - |(x-0)*S.Q| / r = 2 - 2*|x|/k := by
          have := S.depth
          rw [sub_zero,abs_mul,abs_of_pos S.depth]
          unfold r
          field_simp
        have hv' : log (k/|x|) ≤ g x := by
          unfold g lowLabel
          rw [hd]
          refine (log_le_sub_one_of_pos (by positivity)).trans (le_max_of_le_right (le_min ?_ ?_))
          · rw [sub_le_iff_le_add, div_le_iff₀ hp]
            linarith
          · field_simp
            nlinarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*|x|-k by linarith)]
        have hkR : k ≤ S.R := by
          refine le_trans (mul_le_of_le_one_right (half_pos hb).le (pow_le_one₀ hh.1.le hh.2)) ?_
          linarith [S.scale_bound hw]
        have hgap := slice_level (t := t) (x := k) hw (by rw [abs_of_pos hk])
          (by rw [abs_of_pos hk]; exact hkR)
        rw [abs_of_nonneg (angle_pos S.layer hk).le] at hgap
        have haug := (angle_drop S.layer hp he).trans hv'
        rw [angle_abs S.layer] at haug
        have hcost : g x ≤ (n:ℝ)*g x :=
          le_mul_of_one_le_left (lowLabel_range _ _).1 hn
        refine (min_le_left _ _).trans ?_
        rcases min_le_iff.mp hl with ha | ha <;>
          linarith only [ha,haug,hgap,hcost,(lowLabel_range r ((x-0)*S.Q)).1,
            show 0 ≤ g x from (lowLabel_range _ _).1]
    · rw [S.incident_add hf (show Continuous (fun x => (n:ℝ)*g x) from continuous_const.mul hg),
        S.incident_scale, pow_succ]
      unfold h at hv
      linarith only [hi,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]

theorem mean_drop (hw : S.scale β n) :
    S.incident (fun x => S.N - |angle S.a x|) ≤ log (2*S.R/β) + 2*n := by
  obtain ⟨t,ht⟩ := exists_nat_gt S.N
  obtain ⟨f,hf,hl,hi⟩ := slice_sum hw t
  have hc : Continuous (fun x => S.N - |angle S.a x|) :=
    continuous_const.sub (angle_smooth S.a).continuous.abs
  have hp := hw.1
  have hv : 0 ≤ log (2*S.R/β) :=
    log_nonneg ((one_le_div hp).mpr (by linarith [S.scale_bound hw]))
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hw.2.1
  have he := S.incident_compare hc hf (fun x hx => by
    have hh := hl x (S.in_cell hx).1
    rwa [min_eq_left (by nlinarith [abs_nonneg (angle S.a x),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) t)])] at hh)
  exact he.trans (hi.trans (by
    linarith only [show 0 ≤ (n:ℝ)*(1/2:ℝ)^t by positivity]))

theorem mean_loss (hw : S.scale β n) :
    S.incident (loss S) ≤ 2*(log (2*S.R/β) + 2*n) / S.N := by
  have hp := S.N_pos
  have hc : Continuous (fun x => S.N - |angle S.a x|) :=
    continuous_const.sub (angle_smooth S.a).continuous.abs
  have hd : Continuous (fun x => (2 / S.N)*(S.N - |angle S.a x|)) := continuous_const.mul hc
  have he := S.incident_compare (loss_continuous S) hd (fun x hx => by
    refine (loss_bounds (S.in_cell hx).1).2.trans (le_of_eq ?_)
    rw [j, abs_div, abs_of_pos hp]
    field_simp)
  rw [S.incident_scale] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (mean_drop hw) (by positivity : 0 ≤ 2/S.N)).trans ?_)
  exact le_of_eq (by ring)

end Axis

end Fusion.Transport
