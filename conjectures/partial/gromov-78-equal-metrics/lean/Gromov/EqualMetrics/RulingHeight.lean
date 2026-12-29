module

public import Gromov.EqualMetrics.LevelMotion
public import Gromov.EqualMetrics.PlaneObstruction

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric Set

lemma norm_of_unit {z : R n} (h : z ⬝ᵥ z = 1) : ‖z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hh : z i * z i ≤ 1 := (Finset.single_le_sum (f := fun j => z j * z j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq h
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

lemma dot_norm_bound (u v : R n) : |u ⬝ᵥ v| ≤ (n:ℝ) * ‖u‖ * ‖v‖ := by
  rw [mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_card_nsmul Finset.univ (fun j => |u j * v j|) (‖u‖ * ‖v‖)
    (fun i _ => by
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))
  simpa using h

abbrev tolerance : ℝ := 1/262144

def height (F G : R 2 → R 3) (e : R 3) (x : R 2) :=
  16 * (G x ⬝ᵥ e) - dropTail 2 1 (F x) ⬝ᵥ dropTail 2 1 (F x)

variable {F G : R 2 → R 3} {e : R 3}

def Close (F G : R 2 → R 3) := ∀ x ∈ unitCube 2,
    ‖dropTail 2 1 (F x) - x‖ < tolerance ∧ ‖G x‖ < tolerance

lemma Close.height_bounds (h : Close F G) (he : e ⬝ᵥ e = 1) {x : R 2} (hx : x ∈ unitCube 2) :
    -48*tolerance - 2*(‖x‖+tolerance)^2 ≤ height F G e x ∧
    height F G e x ≤ 48*tolerance - ‖dropTail 2 1 (F x)‖^2 := by
  let z := dropTail 2 1 (F x)
  obtain ⟨hf,hg⟩ := h x hx
  have hb : |G x ⬝ᵥ e| ≤ 3*tolerance := by
    refine (dot_norm_bound (G x) e).trans ?_
    have hh := norm_of_unit he
    norm_num
    unfold tolerance at hg
    nlinarith [norm_nonneg (G x)]
  have hh : ‖z‖ ≤ ‖x‖+tolerance := by linarith [norm_le_norm_sub_add z x]
  have ht : z ⬝ᵥ z ≤ 2*(‖x‖+tolerance)^2 := by
    apply (le_abs_self _).trans
    apply (dot_norm_bound z z).trans
    norm_num
    unfold tolerance at hh
    nlinarith [norm_nonneg z]
  have hs : ‖z‖^2 ≤ z ⬝ᵥ z := by
    by_contra! hlt
    rcases (norm_nonneg z).eq_or_lt with hzero|hpos
    · have hnn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [← hzero] at hlt
      linarith
    · exact lt_irrefl _ (dot_small hpos hlt)
  unfold height
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor <;> linarith

lemma Close.interior (h : Close F G) (he : e ⬝ᵥ e = 1) {x a : R 2} (hx : x ∈ unitCube 2)
    (ha : a ∈ unitCube 2) (hm : height F G e a ≤ height F G e x) :
    ‖x‖ < 2 * ‖a‖ + 1/32 := by
  have h₁ := (h.height_bounds he ha).1
  have h₂ := (h.height_bounds he hx).2
  have h₃ := (h x hx).1
  have h₄ := norm_le_norm_sub_add x (dropTail 2 1 (F x))
  rw [norm_sub_rev] at h₄
  by_contra! hh
  unfold tolerance at *
  have hl : 2*‖a‖ + 1/32 - 1/262144 ≤ ‖dropTail 2 1 (F x)‖ := by linarith
  have hs := pow_le_pow_left₀ (by linarith [norm_nonneg a]) hl 2
  nlinarith [norm_nonneg a]

lemma height_continuous (p : Pair F G) (e : R 3) : Continuous (height F G e) := by
  have hf := p.cf.continuous
  have hg := p.cg.continuous
  unfold height dotProduct
  fun_prop

lemma Close.no_peak (h : Close F G) (p : Pair F G) (he : e ⬝ᵥ e = 1)
    {K : Set (R 2)} {x v : R 2} (hx : x ∈ unitCube 2) (hm : IsMaxOn (height F G e) K x)
    (hv : fderiv ℝ G x v = e) {c : ℝ → R 2} (hc : c 0 = x) (hd : HasDerivAt c v 0)
    (hk : ∀ᶠ t in 𝓝 0, c t ∈ K) : False := by
  let Z := dropTail 2 1 ∘ F
  have hdF := p.cf.differentiable (by norm_num)
  have hdG := p.cg.differentiable (by norm_num)
  have hz : Differentiable ℝ Z := (dropTail 2 1).differentiable.comp hdF
  have hh := ((dot_diff hdG (differentiable_const e) x).const_mul 16).sub (dot_diff hz hz x)
  have hmax : IsLocalMax (height F G e ∘ c) 0 := by
    filter_upwards [hk] with t ht
    simpa only [Function.comp_apply,hc] using
      (show (height F G e ∘ c) t ≤ height F G e x from hm ht)
  have hh' : HasDerivAt (height F G e ∘ c) _ 0 :=
    hh.comp_hasDerivAt_of_eq 0 hd hc.symm
  have hm' := hmax.hasDerivAt_eq_zero hh'
  change 16 * (part (fun _ => e) G x v + part G (fun _ => e) x v) -
    (part Z Z x v + part Z Z x v) = 0 at hm'
  rw [part_apply (differentiable_const e),part_apply hdG,part_apply hz,fderiv_fun_const,
    hv,he] at hm'
  change 16 * (G x ⬝ᵥ 0 + 1) - (Z x ⬝ᵥ fderiv ℝ Z x v + Z x ⬝ᵥ fderiv ℝ Z x v) = 0 at hm'
  rw [dotProduct_zero] at hm'
  have hu : fderiv ℝ F x v ⬝ᵥ fderiv ℝ F x v = 1 := by rw [p.gram,hv,he]
  have hu' : ‖fderiv ℝ Z x v‖ ≤ 1 := by
    unfold Z
    rw [fderiv_comp _ (dropTail 2 1).differentiableAt (hdF _),(dropTail 2 1).fderiv]
    exact (drop_norm _).trans (norm_of_unit hu)
  have hZ : ‖Z x‖ ≤ 2 := by
    have ha := (h x hx).1
    unfold tolerance at ha
    change ‖Z x - x‖ < _ at ha
    linarith [norm_le_norm_sub_add (Z x) x,mem_closedBall_zero_iff.mp hx]
  have ht := (le_abs_self _).trans (dot_norm_bound (Z x) (fderiv ℝ Z x v))
  norm_num only [Nat.cast_ofNat] at ht
  nlinarith [norm_nonneg (Z x)]

end Gromov.EqualMetrics.Normal
end
