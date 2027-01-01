module

public import Fusion.Transport.CurvedCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry Filter Topology

variable {S : Cell} {F : Flux S} {k θ Θ ρ x y R Q A : ℝ} {u : Test}

theorem generator_quiet (k θ : ℝ) (z : Rect S) (hρ : 0 < ρ)
    (ht : |pinch A (z.1.val*z.2.val)| < ρ/4)
    (h : ∀ x y, Gate.cutoff A ρ (x*y) = 0 → u (x,y) = 0) : generator k θ u z = 0 := by
  have he := cutoff_quiet hρ ht
  have ho : orbit z.1 z.2 u = fun _ => 0 := by
    funext t
    exact h _ _ (by rw [flow_label,he.eq_of_nhds])
  have hd (i : ℝ) : diagonal z.1 z.2 i u =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Continuous (fun t => (z.1.val+t)*(z.2.val+i*t)) := by fun_prop
    have hp : Tendsto (fun t => (z.1.val+t)*(z.2.val+i*t)) (𝓝 0) (𝓝 (z.1.val*z.2.val)) := by
      simpa using hc.continuousAt (x := 0) |>.tendsto
    filter_upwards [he.comp_tendsto hp] with t ht'
    exact h _ _ ht'
  simp only [generator,parallel,perpendicular,ho,(hd _).deriv.deriv_eq,(hd 1).deriv_eq]
  simp

theorem parallel_cap (R Q ρ k θ x y : ℝ) : parallel k θ (cap R Q ρ) x y = 0 := by
  have ho : orbit x y (cap R Q ρ) = fun _ => Gate.cutoff (R*Q) ρ (x*y) := by
    funext t
    rw [orbit,cap,flow_label]
  simp [parallel,ho]

theorem local_error {M : ℝ} (hp : 0 ≤ M) (ha : admissible S k θ) (hρ : 0 < ρ)
    (quiet : ∀ x y, Gate.cutoff (S.R*S.Q) ρ (x*y) = 0 → u (x,y) = 0)
    (h : ∀ x y, |x| ≤ S.R → |y| ≤ S.Q → ρ/4 ≤ |pinch (S.R*S.Q) (x*y)| →
      parallel k θ u x y = 0 ∧ |perpendicular k u x y| ≤ M)
    (z : Rect S) :
    |generator k θ u z| ≤ (S.a^2*(2*M/ρ))*(z.1.val^2+z.2.val^2) := by
  rcases lt_or_ge |pinch (S.R*S.Q) (z.1.val*z.2.val)| (ρ/4) with ht | ht
  · rw [generator_quiet k θ z hρ ht quiet,abs_zero]
    positivity
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hl,hu⟩ := h _ _ hx hy ht
  obtain ⟨_,_,hd,_⟩ := Gate.active S ha.2.2.1 hρ (label_span hx hy) ht
  have hh : ρ ≤ 2*(z.1.val^2+z.2.val^2) := by
    rw [abs_mul] at hd
    have hv := sq_nonneg (|z.1.val| - |z.2.val|)
    rw [sub_sq,sq_abs,sq_abs] at hv
    linarith
  rw [generator,hl,zero_add,abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
  refine mul_le_mul_of_nonneg_left (hu.trans ?_) (sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
  linarith only [mul_le_mul_of_nonneg_left hh hp]

theorem occupation_bound (ha : admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ) :
    F.weighted ≤ occupationCap S.R S.Q Θ := by
  have hx : 0 ≤ S.diameterSq := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := F.curved_radial ha hs
  have hi : 0 ≤ bentInput S k (radius k) :=
    S.incident_floor ((potential_smooth k).continuous.comp (S.bent_continuous k))
      (fun x _ => by dsimp [Function.comp,potential,radius]; positivity)
  have hm : 0 ≤ 3*S.a^2*load F.heat := mul_nonneg (by positivity) (by unfold load; positivity)
  have hh : k^2*S.diameterSq ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (show S.diameterSq ≤ (S.R+S.Q)^2 by
      unfold Cell.diameterSq; linarith [mul_pos S.span S.depth]) (sq_nonneg k)).trans
        (curvature_small ha.1.le ha.2.1 S.span S.depth).2
  have hd := zero_lt_one.trans_le (S.factor_one ha.2.2.1)
  have hy : 3*F.weighted/S.factor θ^2 ≤ 3/2*S.diameterSq := by
    linarith only [he,hi,hm,mul_le_mul_of_nonneg_right hh hx,hx]
  have hl := (div_le_iff₀ (by positivity : 0 < S.factor θ^2)).mp hy
  have hu : S.factor θ ≤ S.factor Θ := add_le_add_right (mul_le_mul_of_nonneg_right ht hx) 1
  change F.weighted ≤ S.factor Θ^2 * S.diameterSq / 2
  linarith only [hl,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hu 2) hx]

theorem cost_bound {M : ℝ} (ha : admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hρ : 0 < ρ) (hp : 0 ≤ M) (hu : ContDiff ℝ 2 u)
    (quiet : ∀ x y, Gate.cutoff (S.R*S.Q) ρ (x*y) = 0 → u (x,y) = 0)
    (h : ∀ x y, |x| ≤ S.R → |y| ≤ S.Q → ρ/4 ≤ |pinch (S.R*S.Q) (x*y)| →
      parallel k θ u x y = 0 ∧ |perpendicular k u x y| ≤ M) :
    |F.output u - bentInput S k (fun x y => u (x,y))| ≤ 2*M/ρ*occupationCap S.R S.Q Θ*S.a^2 := by
  obtain ⟨hi,he⟩ := hs u hu
  rw [he,add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs
    (F.weighted_integrable.const_mul _) (local_error hp ha hρ quiet h)).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (occupation_bound ha ht hs)
    (by positivity : 0 ≤ S.a^2*(2*M/ρ))).trans ?_
  exact le_of_eq (by ring)

theorem error_bound (ha : admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hρ : 0 < ρ) (hu : ContDiff ℝ 2 u)
    (quiet : ∀ x y, Gate.cutoff (S.R*S.Q) ρ (x*y) = 0 → u (x,y) = 0)
    (h : ∀ x y, |x| ≤ S.R → |y| ≤ S.Q → ρ/4 ≤ |pinch (S.R*S.Q) (x*y)| →
      parallel k θ u x y = 0 ∧ |perpendicular k u x y| ≤ peakCost S.R S.Q Θ ρ) :
    |F.output u - bentInput S k (fun x y => u (x,y))| ≤ charge S.R S.Q Θ ρ*S.a^2 :=
  cost_bound ha ht hs hρ (le_max_left _ _) hu quiet h

end Island

end Fusion.Transport
