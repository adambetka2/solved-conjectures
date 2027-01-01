module

public import CoverEntropy.Collision

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff

variable {V W : Type} [Fintype V] [DecidableEq W]

def ConstantOn (π : V → W) (w : V → ℝ) : Prop :=
  ∀ x y, π x = π y → w x = w y

theorem lift_constant (π : V → W) (p : V → ℝ) : ConstantOn π (liftLaw π p) := by
  intro x y he
  simp only [liftLaw,fibre,he]

theorem lift_nonneg (π : V → W) {p : V → ℝ} (hp : ∀ x, 0 ≤ p x) (x : V) :
    0 ≤ liftLaw π p x := div_nonneg (sum_nonneg fun i _ => hp i) (by positivity)

theorem lift_sum (π : V → W) (p : V → ℝ) : ∑ x, liftLaw π p x = ∑ x, p x := by
  let S := univ.image π
  have hm : ∀ y ∈ (univ : Finset V), π y ∈ S := fun y hy => mem_image_of_mem π hy
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm p]
  refine sum_congr rfl fun z hz => ?_
  let s := univ.filter (fun y => π y = z)
  have hc : (0 : ℝ) < s.card := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
  calc
    _ = ∑ _x ∈ s, (∑ y ∈ s, p y) / s.card := by
      refine sum_congr rfl fun x hx => ?_
      simp only [liftLaw,fibre,(mem_filter.mp hx).2,s]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']

theorem fibre_test (π : V → W) (p : V → ℝ) {w : V → ℝ}
    (hw : ConstantOn π w) (hn : ∀ x, 0 ≤ w x) :
    ∑ y, w y * (p y / liftLaw π p y) ≤ ∑ y, w y := by
  let S := univ.image π
  have hm : ∀ y ∈ (univ : Finset V), π y ∈ S := fun y hy => mem_image_of_mem π hy
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm w]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  change ∑ y ∈ fibre π x, w y * (p y / liftLaw π p y) ≤ ∑ y ∈ fibre π x, w y
  have he (y) (hy : y ∈ fibre π x) := (mem_filter.mp hy).2
  calc
    _ = ∑ y ∈ fibre π x, w x * (p y / liftLaw π p x) := by
      exact sum_congr rfl fun y hy => by rw [hw _ _ (he y hy), lift_constant π p _ _ (he y hy)]
    _ ≤ ∑ _y ∈ fibre π x, w x := by
      rw [← mul_sum, ← sum_div, sum_const, nsmul_eq_mul, mul_comm _ (w x)]
      apply mul_le_mul_of_nonneg_left _ (hn _)
      unfold liftLaw
      by_cases h : ∑ y ∈ fibre π x, p y = 0
      · simp [h]
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ h]
    _ = _ := sum_congr rfl fun y hy => (hw _ _ (he y hy)).symm

private theorem log_test {a p w m t c : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (hm : 0 ≤ m) (ht : 0 ≤ t) (hc : 0 < c)
    (hs : 0 < p → 0 < w) (hu : 0 < a → 0 < t) (hb : a ≤ c * p * m) :
    a * Real.log t ≤ a * (Real.log c + Real.log (p / w)) + w * m * t - a := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add,sub_zero]
    exact mul_nonneg (mul_nonneg hw hm) ht
  have hp' : 0 < p := hp.lt_of_ne (by intro h'; rw [← h',mul_zero,zero_mul] at hb; exact h.not_ge hb)
  have hw' := hs hp'
  have ht' := hu h
  have hd := mul_pos hc (div_pos hp' hw')
  have hl := Real.log_le_sub_one_of_pos (div_pos ht' hd)
  rw [Real.log_div ht'.ne' hd.ne', Real.log_mul hc.ne' (div_pos hp' hw').ne'] at hl
  have hlim : a * (t / (c * (p / w))) ≤ w * m * t := by
    apply (mul_le_mul_of_nonneg_right hb (div_pos ht' hd).le).trans
    apply le_of_eq
    field_simp
  linarith [mul_le_mul_of_nonneg_left hl ha]

theorem restart_bound (π : V → W) (p q : V → ℝ) (M A : V → V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hm : ∀ x y, 0 ≤ M x y) (hm1 : ∀ x, ∑ y, M x y = 1)
    (ha : ∀ x y, 0 ≤ A x y) (hr : ∀ x, ∑ y, A x y = p x)
    (hs : ∀ y, ∑ x, A x y = q y)
    (hl : ConstantOn π (fun y => ∑ x, liftLaw π p x * M x y))
    {c : ℝ} (hc : 0 < c) (hb : ∀ x y, A x y ≤ c * p x * M x y) :
    kl q (liftLaw π q) ≤ kl p (liftLaw π p) + Real.log c := by
  let w := liftLaw π p
  let z (y : V) := ∑ x, w x * M x y
  let t (y : V) := q y / liftLaw π q y
  let f (x : V) := Real.log c + Real.log (p x / w x)
  have hn : ∀ x, 0 ≤ w x := lift_nonneg π hp
  have hq (y : V) : 0 ≤ q y := by rw [← hs]; exact sum_nonneg fun x _ => ha x y
  have hz (y : V) : 0 ≤ z y := sum_nonneg fun x _ => mul_nonneg (hn _) (hm x y)
  have ht (y : V) : 0 ≤ t y := div_nonneg (hq y) (lift_nonneg π hq y)
  have hu (x y : V) (h : 0 < A x y) : 0 < t y := by
    have hh : 0 < q y := by
      rw [← hs]
      exact h.trans_le (single_le_sum (fun i _ => ha i y) (mem_univ _))
    exact div_pos hh (lift_pos π hq hh)
  have hz1 : ∑ y, z y = 1 := by
    unfold z w
    rw [sum_comm]
    simp only [← mul_sum, hm1, mul_one, lift_sum, h1]
  have htest : ∑ y, z y * t y ≤ 1 := (fibre_test π q hl hz).trans_eq hz1
  have hq1 : ∑ y, q y = 1 := by simp_rw [← hs]; rw [sum_comm]; simp_rw [hr,h1]
  have hv (y : V) : q y * Real.log (t y) ≤ (∑ x, A x y * f x) + z y * t y - q y := by
    have hh := sum_le_sum (s := univ) (fun x _ => log_test (ha x y) (hp x)
      (hn x) (hm x y) (ht y) hc (lift_pos π hp) (hu x y) (hb x y))
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hs] at hh
    exact hh
  have hu' : ∑ y, ∑ x, A x y * f x = Real.log c + kl p w := by
    rw [sum_comm]
    simp only [← sum_mul,hr,f,mul_add,sum_add_distrib, h1,one_mul,kl]
  have hh := sum_le_sum (s := univ) (fun y _ => hv y)
  rw [sum_sub_distrib, sum_add_distrib, hu', hq1] at hh
  change ∑ y, q y * Real.log (t y) ≤ kl p w + Real.log c
  linarith

theorem score_bound (π : V → W) {p : V → ℝ} (hp : ∀ x, 0 ≤ p x)
    {f : V → ℝ} (hf : ∀ x, 0 < f x)
    (ht : ∑ x, liftLaw π p x * f x ≤ ∑ x, p x) :
    ∑ x, p x * Real.log (f x) ≤ kl p (liftLaw π p) := by
  have he (x) := log_test (hp x) (hp x) (lift_nonneg π hp x) (m := 1) zero_le_one
    (hf x).le (c := 1) zero_lt_one (lift_pos π hp) (fun _ => hf x) (by simp)
  have hh := sum_le_sum (s := univ) (fun x _ => he x)
  simp only [Real.log_one,zero_add,mul_one,sum_sub_distrib,sum_add_distrib] at hh
  unfold kl
  linarith

theorem kl_nonneg (π : V → W) {p : V → ℝ} (hp : ∀ x, 0 ≤ p x) :
    0 ≤ kl p (liftLaw π p) := by
  simpa using score_bound π hp (f := fun _ => 1) (fun _ => zero_lt_one)
    (by simp [lift_sum])

theorem relative_test (π : V → W) {p q : V → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) :
    ∑ x, p x * Real.log (q x / liftLaw π q x) ≤ kl p (liftLaw π p) :=
  score_bound π hp (fun x => div_pos (hq x) (lift_pos π (fun i => (hq i).le) (hq x)))
    ((fibre_test π q (lift_constant π p) (lift_nonneg π hp)).trans_eq (lift_sum π p))

end CoverEntropy
end
