module

public import CoverEntropy.UpperTail

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

theorem branching (hd : 3 ≤ d) : 2 ≤ (d : ℝ)-1 := by
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem speed_pos (hd : 3 ≤ d) : 0 < speed d := by
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by linarith)

theorem sum_hit {V : Type} [Fintype V] {f : V → ℝ} (h : 0 < ∑ y, f y) :
    ∃ y, 0 < f y := by
  by_contra! hh
  exact h.not_ge (sum_nonpos fun y _ => hh y)

theorem test_tv {V : Type} [Fintype V] (f p q : V → ℝ) (hp : ∑ y, p y = 1)
    (hq : ∑ y, q y = 1) (hf : ∀ y, 0 ≤ f y) (hu : ∀ y, f y ≤ 1) :
    (∑ y, p y * f y) - ∑ y, q y * f y ≤ tvDist p q := by
  rw [tvDist_eq_sum_pos_part hp hq,← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (hf y)).trans
    (mul_le_of_le_one_right (le_max_right _ _) (hu y))

namespace Walk

variable (G : Walk d) (hd : 3 ≤ d)
include hd

theorem tail_mass (n : ℕ) {a x y : Fin G.size} (h : 0 < G.tailLaw n a x y) :
    1 ≤ ((d : ℝ)-1)^n * G.tailLaw n a x y := by
  let _ := G.dec
  have hq : 0 < (d : ℝ)-1 := by linarith [branching hd]
  induction n generalizing a x with
  | zero =>
    simp [tailLaw] at h
    by_cases he : x = y <;> simp_all [tailLaw]
  | succ n ih =>
    rw [tailLaw] at h ⊢
    obtain ⟨z,hz⟩ := sum_hit h
    split at hz
    · rename_i hzx
      have hh := ih ((div_pos_iff_of_pos_right hq).mp hz)
      have hs := single_le_sum (f := fun z => if G.graph.Adj x z ∧ z ≠ a then
        G.tailLaw n x z y / ((d : ℝ)-1) else 0)
        (fun z _ => ite_nonneg (div_nonneg (G.tail_nonneg hd _ _ _ _) hq.le) le_rfl) (mem_univ z)
      rw [ite_eq_left hzx] at hs
      exact hh.trans (le_trans (le_of_eq (by rw [pow_succ]; field_simp))
        (mul_le_mul_of_nonneg_left hs (pow_pos hq _).le))
    · exact (lt_irrefl _ hz).elim

theorem endpoint_mass (n : ℕ) {x y : Fin G.size} (h : 0 < G.endpoint n x y) :
    1 ≤ (d : ℝ) * ((d : ℝ)-1)^n * G.endpoint n x y := by
  let _ := G.dec
  have hq : 1 ≤ (d : ℝ)-1 := by linarith [branching hd]
  have h0 : 0 < (d : ℝ) := by linarith
  cases n with
  | zero =>
    simp [endpoint] at h
    by_cases he : x = y
    · simp [endpoint,he]; linarith
    simp [he] at h
  | succ n =>
    rw [endpoint] at h ⊢
    obtain ⟨z,hz⟩ := sum_hit h
    have hh := G.tail_mass hd n (pos_of_mul_pos_right hz (G.kernel.nonneg _ _))
    have ha := G.supported (pos_of_mul_pos_left hz (G.tail_nonneg hd _ _ _ _)).ne'
    have hs := single_le_sum (f := fun z => G.kernel.P x z * G.tailLaw n x z y)
      (fun z _ => mul_nonneg (G.kernel.nonneg _ _) (G.tail_nonneg hd _ _ _ _)) (mem_univ z)
    rw [G.transition,ite_eq_left ha] at hs
    have hp := pow_le_pow_right₀ hq (Nat.le_succ n)
    exact hh.trans ((mul_le_mul_of_nonneg_right hp (G.tail_nonneg hd _ _ _ _)).trans
      (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hs
        (mul_nonneg h0.le (pow_nonneg (zero_le_one.trans hq) _)))))

end Walk
end CoverEntropy
end
