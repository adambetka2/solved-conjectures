module

public import CoverEntropy.WalkCoupling

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff

variable {d : ℕ}

namespace Walk

variable (G : Walk d) (hd : 3 ≤ d)

include hd in
private theorem average_step (x z : Fin G.size) :
    ∑ a, G.kernel.P x a * G.step a x z = G.kernel.P x z := by
  calc
    _ = ∑ a, G.kernel.P x z * G.step z x a := by
      refine sum_congr rfl fun a _ => ?_
      by_cases h : a = z
      · subst a; rfl
      simp only [step,ite_eq_right h,ite_eq_right (Ne.symm h)]
      ring
    _ = _ := by
      rw [← mul_sum]
      by_cases hz : G.kernel.P x z = 0
      · simp [hz]
      rw [G.step_sum hd (G.supported hz).symm,mul_one]

include hd in
private theorem average_tail (n : ℕ) (x y : Fin G.size) :
    ∑ a, G.kernel.P x a * G.tailLaw n a x y = G.endpoint n x y := by
  cases n with
  | zero =>
    simp only [tailLaw,endpoint,← sum_mul,G.kernel.row_sum,one_mul]
  | succ n =>
    simp only [G.tail_step hd,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,G.average_step hd,endpoint]

include hd in
private theorem remove_previous (n : ℕ) (a x y : Fin G.size) :
    G.tailLaw (n+1) a x y =
      factor d * (G.endpoint (n+1) x y - G.kernel.P x a * G.tailLaw n x a y) := by
  rw [G.tail_step hd, endpoint]
  have he (z) : G.step a x z * G.tailLaw n x z y = factor d *
      (G.kernel.P x z * G.tailLaw n x z y -
        if z = a then G.kernel.P x z * G.tailLaw n x z y else 0) := by
    by_cases hz : z = a <;> simp [step,hz,mul_assoc]
  simp only [he, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem endpoint_one (x y : Fin G.size) : G.endpoint 1 x y = G.kernel.P x y := by
  simp [endpoint,tailLaw,mul_ite]

include hd in
theorem recurrence (n : ℕ) (x y : Fin G.size) :
    G.endpoint (n+2) x y = factor d *
      ((∑ z, G.kernel.P x z * G.endpoint (n+1) z y) - 1 / d * G.endpoint n x y) := by
  let _ := G.dec
  rw [endpoint, ← G.average_tail hd n x y, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [G.remove_previous hd]
  by_cases hz : G.kernel.P x z = 0
  · simp [hz]
  rw [G.transition z x, ite_eq_left (G.supported hz).symm]
  ring

end Walk

namespace Cover

variable (G : Cover d)

theorem projected (f : Fin G.base.size → ℝ) (x : Fin G.up.size) :
    ∑ a, f (G.proj a) * G.up.kernel.P a x =
      ∑ b, f b * G.base.kernel.P b (G.proj x) := by
  let _ := G.up.dec
  let _ := G.base.dec
  simp_rw [G.up.kernel.symm _ x, G.base.kernel.symm _ (G.proj x), G.up.transition,
    G.base.transition, mul_ite, mul_zero, ← sum_filter]
  refine sum_bij (fun a _ => G.proj a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(G.localBij x).mapsTo (mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact (G.localBij x).injOn (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  · intro b hb
    obtain ⟨a,ha,he⟩ := (G.localBij x).surjOn (mem_filter.mp hb).2
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,he⟩

private theorem next {w : Fin G.up.size → ℝ} (hw : ConstantOn G.proj w) :
    ConstantOn G.proj (fun y => ∑ x, w x * G.up.kernel.P x y) := by
  choose v hv using G.onto
  let f := w ∘ v
  have he : w = fun x => f (G.proj x) := funext fun x => hw _ _ (hv (G.proj x)).symm
  intro x y h
  rw [he]
  simp only [G.projected f, h]

theorem endpoint_constant (hd : 3 ≤ d) (n : ℕ) {w : Fin G.up.size → ℝ}
    (hw : ConstantOn G.proj w) :
    ConstantOn G.proj (fun y => ∑ x, w x * G.up.endpoint n x y) := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero => simpa [Walk.endpoint,mul_ite] using hw
  | one => simpa only [G.up.endpoint_one] using G.next hw
  | more n ih jh =>
    have he (y) : ∑ x, w x * G.up.endpoint (n+2) x y = Walk.factor d *
        ((∑ z, (∑ x, w x * G.up.kernel.P x z) * G.up.endpoint (n+1) z y) -
          1 / d * ∑ x, w x * G.up.endpoint n x y) := by
      simp only [G.up.recurrence hd n, mul_left_comm (w _) (Walk.factor d), ← mul_sum]
      congr 1
      simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    intro x y h
    simp only [he, jh (G.next hw) x y h, ih hw x y h]

theorem propagate_from (hd : 3 ≤ d) (r s : ℕ) (x : Fin G.up.size) :
    kl (G.up.endpoint (r+s) x) (liftLaw G.proj (G.up.endpoint (r+s) x)) ≤
      kl (G.up.endpoint r x) (liftLaw G.proj (G.up.endpoint r x)) + Real.log (Walk.factor d) := by
  obtain ⟨A,ha,hr,hs,hb⟩ := G.up.coupled hd r s x
  exact restart_bound G.proj _ _ (G.up.endpoint s) A
    (G.up.endpoint_nonneg hd r x) (G.up.endpoint_sum hd r x)
    (G.up.endpoint_nonneg hd s) (G.up.endpoint_sum hd s) ha hr hs
    (G.endpoint_constant hd s (lift_constant _ _)) (lt_of_lt_of_le zero_lt_one (Walk.factor_one hd)) hb

end Cover

theorem propagation : Propagation := by
  intro d hd G r s
  have : Nonempty (Fin G.up.size) := G.up.connected.nonempty
  have hn : (0 : ℝ) < Fintype.card (Fin G.up.size) := by positivity
  unfold deficit
  have h := sum_le_sum (s := univ) fun x _ => G.propagate_from hd r s x
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  have hh := div_le_div_of_nonneg_right h hn.le
  rwa [add_div, mul_div_cancel_left₀ _ hn.ne'] at hh

theorem collision_propagation (G : Cover d) (hd : 3 ≤ d) (r s : ℕ) :
    deficit G.proj (G.up.endpoint (r+s)) ≤
      2 * Real.log (1 + residual G.proj (G.up.endpoint r)) + Real.log (Walk.factor d) := by
  have : Nonempty (Fin G.up.size) := G.up.connected.nonempty
  exact (propagation d hd G r s).trans (add_le_add_left
    (collision_bound G.proj _ (G.up.endpoint_nonneg hd r) (G.up.endpoint_sum hd r)) _)
end CoverEntropy
end
