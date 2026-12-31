import Fourth

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Path

theorem telescope (x : ℕ → ℝ) (n : ℕ) :
    (x 0-x n)^2 ≤ (n:ℝ)*∑ i ∈ range n, (x i - x (i+1))^2 := by
  simpa [-sum_sub_distrib,sum_range_sub'] using sum_mul_sq_le_sq_mul_sq (range n)
    (fun _ => (1:ℝ)) (fun i => x i-x (i+1))

variable {ι : Type} [Fintype ι]

theorem averaged (x : ι → ℕ → ℝ) (n : ℕ) (g : ℝ)
    (step : ∀ i < n, ∑ k, (x k i-x k (i+1))^2 ≤ g) :
    ∑ k, (x k 0-x k n)^2 ≤ (n:ℝ)^2*g := by
  calc
    _ ≤ ∑ k, (n:ℝ)*∑ i ∈ range n, (x k i - x k (i+1))^2 :=
      sum_le_sum fun k _ => telescope (x k) n
    _ = (n:ℝ)*∑ i ∈ range n, ∑ k, (x k i-x k (i+1))^2 := by
      rw [← mul_sum,sum_comm]
    _ ≤ (n:ℝ)*∑ _i ∈ range n, g := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun i hi => step i (mem_range.mp hi)
    _ = _ := by simp; ring

def form (A : ι → ι → ℝ) (x : ι → ℝ) := ∑ i, ∑ j, A i j*(x i-x j)^2

theorem identity {A : ι → ι → ℝ} {x : ι → ℝ} {r a : ℝ}
    (rows : ∀ i, ∑ j, A i j = r)
    (cols : ∀ j, ∑ i, A i j = r)
    (mode : ∀ i, ∑ j, A i j*x j = a*x i) :
    form A x = 2*(r-a)*∑ i, (x i)^2 := by
  have ee (i j : ι) : A i j*(x i-x j)^2 =
      A i j*(x i)^2+A i j*(x j)^2-2*x i*(A i j*x j) := by ring
  have h : ∑ i, ∑ j, A i j*(x j)^2 = ∑ j, r*(x j)^2 := by
    rw [sum_comm]
    simp_rw [← sum_mul,cols]
  unfold form
  simp_rw [ee,sum_sub_distrib,sum_add_distrib]
  rw [h]
  simp_rw [← sum_mul,rows,← mul_sum,mode]
  simp only [mul_sum]
  rw [← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dominate {A : ι → ι → ℝ} {x : ι → ℝ} {r a : ℝ}
    (rows : ∀ i, ∑ j, A i j = r) (cols : ∀ j, ∑ i, A i j = r)
    (mode : ∀ i, ∑ j, A i j*x j = a*x i)
    (nonzero : ∃ i, x i ≠ 0) (good : 0 ≤ form A x) :
    a ≤ r := by
  rw [identity rows cols mode] at good
  obtain ⟨i,hi⟩ := nonzero
  have hp : 0 < ∑ j, (x j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  by_contra! h
  linarith only [good,mul_neg_of_neg_of_pos (show 2*(r-a)<0 by linarith) hp]

theorem distance_decay (n : ℕ) :
    ((n:ℝ)+5)^2*(1/10)^n ≤ 25 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (1/10:ℝ) n]
    have h : ((n:ℝ)+1+5)^2/10 ≤ ((n:ℝ)+5)^2 := by
      nlinarith [show (0:ℝ) ≤ n by positivity]
    linarith only [ih,mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (1/10)^n by positivity)]

theorem absorption {b a g f : ℝ} (hb : |b| ≤ 1/1000) (ha : 1/300 ≤ a) (hg : 0 ≤ g)
    (est : a*b^2*g-25/4*296*b^4*g ≤ f) : 0 ≤ f := by
  have h : b^2 ≤ (1/1000:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hh : 0 ≤ a*b^2-25/4*296*b^4 := by
    linarith only [mul_nonneg (show 0 ≤ a-25/4*296*b^2 by linarith) (sq_nonneg b)]
  linarith only [est,mul_nonneg hh hg]

end YM.Path

#print axioms YM.Path.telescope
#print axioms YM.Path.averaged
#print axioms YM.Path.identity
#print axioms YM.Path.dominate
#print axioms YM.Path.distance_decay
#print axioms YM.Path.absorption
