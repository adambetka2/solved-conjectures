module

public import CoverEntropy.Propagation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset

variable {V : Type} [Fintype V] {M : V → V → ℝ} {c : ℝ}

def Coupled (M : V → V → ℝ) (c : ℝ) (p q : V → ℝ) : Prop :=
  ∃ A : V → V → ℝ, (∀ x y, 0 ≤ A x y) ∧ (∀ x, ∑ y, A x y = p x) ∧
    (∀ y, ∑ x, A x y = q y) ∧ (∀ x y, A x y ≤ c * p x * M x y)

private theorem mix (w : V → ℝ) (p q : V → V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i ≠ 0 → Coupled M c (p i) (q i)) :
    Coupled M c (fun x => ∑ i, w i * p i x) (fun y => ∑ i, w i * q i y) := by
  classical
  unfold Coupled at h
  choose! A ha hr hs hb using h
  refine ⟨fun x y => ∑ i, w i * A i x y, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine sum_nonneg fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    exact mul_nonneg (hw _) (ha i hi x y)
  · intro x
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    by_cases hi : w i = 0
    · simp [hi]
    rw [hr i hi]
  · intro y
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    by_cases hi : w i = 0
    · simp [hi]
    rw [hs i hi]
  · intro x y
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    exact (mul_le_mul_of_nonneg_left (hb i hi x y) (hw i)).trans_eq (by ring)

namespace Walk

variable {d : ℕ} (G : Walk d) (hd : 3 ≤ d)

def factor (d : ℕ) := (d : ℝ) / ((d : ℝ) - 1)

def step (a x z : Fin G.size) :=
  if z = a then 0 else factor d * G.kernel.P x z

include hd in
theorem factor_one : 1 ≤ factor d := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 1)).mpr (by linarith)

include hd in
theorem step_nonneg (a x z : Fin G.size) : 0 ≤ G.step a x z := by
  unfold step
  split
  · exact le_rfl
  exact mul_nonneg (zero_le_one.trans (factor_one hd)) (G.kernel.nonneg x z)

theorem supported {x z : Fin G.size} (h : G.kernel.P x z ≠ 0) : G.graph.Adj x z := by
  let _ := G.dec
  by_contra hn
  exact h ((G.transition x z).trans (ite_eq_right hn))

theorem step_supported {a x z : Fin G.size} (h : G.step a x z ≠ 0) : G.graph.Adj x z := by
  apply G.supported
  intro hh
  simp [step,hh] at h

include hd in
theorem tail_step (n : ℕ) (a x y : Fin G.size) :
    G.tailLaw (n+1) a x y = ∑ z, G.step a x z * G.tailLaw n x z y := by
  let _ := G.dec
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  rw [tailLaw]
  refine sum_congr rfl fun z _ => ?_
  rw [step,G.transition]
  by_cases hz : G.graph.Adj x z
  · by_cases ha : z = a
    · simp [ha]
    simp only [hz,ha,ne_eq,not_false_eq_true,and_self,ite_true,ite_false,factor]
    field_simp
  simp [hz]

include hd in
theorem step_sum {a x : Fin G.size} (hx : G.graph.Adj a x) :
    ∑ z, G.step a x z = 1 := by
  let _ := G.dec
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hq : (d : ℝ) - 1 ≠ 0 := by linarith
  have he (z) : G.step a x z =
      factor d * G.kernel.P x z - if z = a then factor d * G.kernel.P x z else 0 := by
    by_cases hz : z = a <;> simp [step,hz]
  simp only [he,sum_sub_distrib,← mul_sum,G.kernel.row_sum,mul_one,sum_ite_eq',mem_univ,ite_true]
  rw [G.transition,ite_eq_left hx.symm,factor]
  field_simp

include hd in
theorem tail_nonneg (n : ℕ) (a x y : Fin G.size) : 0 ≤ G.tailLaw n a x y := by
  induction n generalizing a x with
  | zero => rw [tailLaw]; split <;> norm_num
  | succ n ih =>
    rw [G.tail_step hd]
    exact sum_nonneg fun z _ => mul_nonneg (G.step_nonneg hd _ _ _) (ih _ _)

include hd in
theorem tail_sum (n : ℕ) {a x : Fin G.size} (hx : G.graph.Adj a x) :
    ∑ y, G.tailLaw n a x y = 1 := by
  induction n generalizing a x with
  | zero => simp [tailLaw]
  | succ n ih =>
    simp_rw [G.tail_step hd]
    rw [sum_comm, ← G.step_sum hd hx]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum]
    by_cases hz : G.step a x z = 0
    · simp [hz]
    rw [ih (G.step_supported hz), mul_one]

include hd in
theorem endpoint_nonneg (n : ℕ) (x y : Fin G.size) : 0 ≤ G.endpoint n x y := by
  cases n with
  | zero => rw [endpoint]; split <;> norm_num
  | succ n =>
    rw [endpoint]
    exact sum_nonneg fun z _ => mul_nonneg (G.kernel.nonneg x z) (G.tail_nonneg hd _ _ _ _)

include hd in
theorem endpoint_sum (n : ℕ) (x : Fin G.size) : ∑ y, G.endpoint n x y = 1 := by
  cases n with
  | zero => simp [endpoint]
  | succ n =>
    simp_rw [endpoint]
    rw [sum_comm, ← G.kernel.row_sum x]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum]
    by_cases hz : G.kernel.P x z = 0
    · simp [hz]
    rw [G.tail_sum hd n (G.supported hz),mul_one]

private theorem initial (s : ℕ) (x : Fin G.size) (q : Fin G.size → ℝ)
    (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y = 1)
    (hu : ∀ y, q y ≤ factor d * G.endpoint s x y) :
    Coupled (G.endpoint s) (factor d) (G.endpoint 0 x) q := by
  refine ⟨fun i y => if x = i then q y else 0, ?_, ?_, ?_, ?_⟩
  · intro i y; by_cases hi : x = i <;> simp [hi,hq]
  · intro i; by_cases hi : x = i <;> simp [hi, hs, endpoint]
  · intro y; simp
  · intro i y
    by_cases hi : x = i
    · subst i; simpa [endpoint] using hu y
    simp [hi,endpoint]

include hd in
private theorem tail_bound (s : ℕ) (a x y : Fin G.size) :
    G.tailLaw s a x y ≤ factor d * G.endpoint s x y := by
  cases s with
  | zero =>
    change G.endpoint 0 x y ≤ _
    exact le_mul_of_one_le_left (G.endpoint_nonneg hd _ _ _) (factor_one hd)
  | succ s =>
    rw [G.tail_step hd, endpoint, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (G.tail_nonneg hd _ _ _ _)
    unfold step
    split
    · exact mul_nonneg (zero_le_one.trans (factor_one hd)) (G.kernel.nonneg _ _)
    exact le_rfl

include hd in
private theorem tail_coupled (r s : ℕ) {a x : Fin G.size} (hx : G.graph.Adj a x) :
    Coupled (G.endpoint s) (factor d) (G.tailLaw r a x) (G.tailLaw (r+s) a x) := by
  induction r generalizing a x with
  | zero =>
    rw [zero_add]
    exact G.initial s x _ (G.tail_nonneg hd s a x) (G.tail_sum hd s hx)
      (G.tail_bound hd s a x)
  | succ r ih =>
    rw [Nat.succ_add]
    have he (n : ℕ) : G.tailLaw (n+1) a x =
        fun y => ∑ z, G.step a x z * G.tailLaw n x z y := funext (G.tail_step hd n a x)
    rw [he, he]
    exact mix _ _ _ (G.step_nonneg hd a x) (fun _ hz => ih (G.step_supported hz))

include hd in
theorem coupled (r s : ℕ) (x : Fin G.size) :
    Coupled (G.endpoint s) (factor d) (G.endpoint r x) (G.endpoint (r+s) x) := by
  cases r with
  | zero =>
    rw [zero_add]
    exact G.initial s x _ (G.endpoint_nonneg hd _ x) (G.endpoint_sum hd _ x)
      (fun y => le_mul_of_one_le_left (G.endpoint_nonneg hd _ x y) (factor_one hd))
  | succ r =>
    rw [Nat.succ_add]
    have he (n : ℕ) : G.endpoint (n+1) x =
        fun y => ∑ z, G.kernel.P x z * G.tailLaw n x z y := by funext y; rw [endpoint]
    rw [he, he]
    exact mix _ _ _ (G.kernel.nonneg x) (fun _ hz => G.tail_coupled hd r s (G.supported hz))

end Walk
end CoverEntropy
end
