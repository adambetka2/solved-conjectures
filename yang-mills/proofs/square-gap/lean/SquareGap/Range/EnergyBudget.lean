module

public import SquareGap.Range.LinkResidual

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace
open Results.YMSquareBound.Layers

namespace Results.YMSquareBound.Range
namespace Overlap

structure Allocation where
  A : ℝ
  B : ℝ
  v : ℝ
  D : ℝ
  r : ℝ
  K : Fin 4 → ℝ
  scale : Fin 4 → ℝ
  Y : Fin 4 → Fin 4 → ℝ
  μ : Fin 4 → Fin 4 → ℝ

namespace Allocation

variable (P : Allocation)

def R : ℝ := P.D * P.r

def W (x : ℝ) : ℝ := x * (P.r * (1 + 3 * P.A))

def U (x : ℝ) : ℝ := x * (P.v * (1 - P.A))

def rebate (i j : Fin 4) : ℝ := P.Y i j * P.μ i j

def off (g : ℝ) (i j : Fin 4) : ℝ := P.R * g - P.rebate i j - P.rebate j i

def diag (w : Fin 4 → ℝ) (g : ℝ) (i : Fin 4) : ℝ :=
  P.R * (w i - g) - P.K i - ∑ j ∈ univ.erase i, P.Y j i * P.μ j i ^ 2

end Allocation

structure Valid (P : Allocation) (a d : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (w : Fin 4 → ℝ) (g : ℝ) : Prop where
  first : P.A ∈ Set.Icc (0 : ℝ) 1
  next : 0 ≤ P.B
  cap₂ : ∀ i j, i ≠ j → a i j ≤ P.A
  cap₃ : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → b i j k ≤ P.B
  wt : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1
  positive : 0 < P.D ∧ 0 < P.r
  ve : P.v = P.D + (1 + 3 * P.A)
  re : P.r = P.D - (1 - P.A) * (1 + 2 * P.B)
  sum : P.v + g = ∑ i, w i
  cost : ∀ i, Layers.Cost a d b (P.R * w i) (P.W (w i)) (fun _ => P.U (w i)) i (P.K i) (P.Y i)
  y0 : ∀ i j, 0 ≤ P.Y i j
  off0 : ∀ i j, i ≠ j → 0 ≤ P.off g i j
  scales : ∀ i, 0 < P.scale i
  symm : ∀ i j, d i j = d j i
  row : ∀ i, ∑ j ∈ univ.erase i, P.off g i j * d i j * P.scale j ≤ P.diag w g i * P.scale i

variable {P : Allocation} {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ} {g : ℝ}

lemma Valid.transport (h : Valid P a d b w g) {a' d' : Fin 4 → Fin 4 → ℝ} {b' : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (ea : a = a') (ed : d = d') (eb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → b i j k = b' i j k) :
    Valid P a' d' b' w g := by
  subst a' d'
  refine { h with
    cap₃ := fun i j k ij ik jk => (eb i j k ij ik jk).symm.trans_le (h.cap₃ i j k ij ik jk)
    cost := ?_ }
  intro i x u z y α h0 hy hd top low proj
  refine h.cost i x u z y α h0 hy hd ?_ low ?_
  · intro j k l ij ik il jk jl kl
    rw [eb i k l ik il kl]
    exact top j k l ij ik il jk jl kl
  · intro j k l ij ik il jk jl kl
    rw [eb i k l ik il kl, eb j k l jk jl kl]
    exact proj j k l ij ik il jk jl kl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : Layers H}

lemma one_rebate (L : Layers H) {j : Fin 4} (x : H) {y : H} (hy : y ∈ L.space {j})
    (c : ℝ) : 2 * c * ⟪x, y⟫ ≤ ‖L.P {j} x‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2 := by
  have p := sq_nonneg ‖L.P {j} x - c • y‖
  rw [norm_sub_sq_real, inner_smul_right, L.inner_P, L.P_of_mem hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at p
  linarith only [p]

def refunds (L : Layers H) (P : Allocation) (f : Fin 4 → H) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, P.Y i j * ‖L.P {j} (f i)‖ ^ 2

lemma rebates (test : Valid P a d b w g) {f : Fin 4 → H} (m : ∀ i, f i ∈ L.space {i}) :
    (∑ i, ∑ j ∈ univ.erase i, (P.rebate i j + P.rebate j i) * ⟪f i, f j⟫) ≤
      refunds L P f + ∑ i, (∑ j ∈ univ.erase i, P.Y j i * P.μ j i ^ 2) * ‖f i‖ ^ 2 := by
  have e := sum_swap fun i j => P.rebate i j * ⟪f i, f j⟫
  have d := sum_swap fun i j => P.Y j i * P.μ j i ^ 2 * ‖f i‖ ^ 2
  have eq : ∀ i j, P.rebate j i * ⟪f j, f i⟫ = P.rebate j i * ⟪f i, f j⟫ :=
    fun i j => congrArg (P.rebate j i * ·) (real_inner_comm _ _)
  simp only [eq] at e
  simp only [add_mul, sum_add_distrib, sum_mul, ← e, d, refunds]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold Allocation.rebate
  linarith only [mul_le_mul_of_nonneg_left (one_rebate L (f i) (m j) (P.μ i j)) (test.y0 i j)]

lemma single_budget (test : Valid P a d b w g) (pairs : L.Pairs a d b) {f : Fin 4 → H}
    (m : ∀ i, f i ∈ L.space {i}) (z : ∀ i, ⟪f i, L.one⟫ = 0) :
    P.R * g * ‖∑ i, f i‖ ^ 2 + (∑ i, P.K i * ‖f i‖ ^ 2) - refunds L P f ≤
      P.R * ∑ i, w i * ‖f i‖ ^ 2 := by
  let O := fun i j => P.off g i j * d i j
  have h0 : ∀ i j, i ≠ j → 0 ≤ O i j := fun i j ij => mul_nonneg (test.off0 i j ij) (pairs.d0 i j)
  have e : ∀ i j, O i j = O j i := by
    intro i j
    unfold O Allocation.off
    rw [test.symm i j]
    ring
  have off : ∑ i, ∑ j ∈ univ.erase i, P.off g i j * ⟪f i, f j⟫ ≤ ∑ i, P.diag w g i * ‖f i‖ ^ 2 := by
    refine le_trans ?_ (form_le (x := fun i => ‖f i‖) h0 e test.scales test.row)
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    have ij := (ne_of_mem_erase hj).symm
    unfold O
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (proj_pair pairs ij (m i) (m j) (z i) (z j)) (test.off0 i j ij)
  have e1 : ∀ i j, P.off g i j * ⟪f i, f j⟫ = P.R * g * ⟪f i, f j⟫ -
      (P.rebate i j + P.rebate j i) * ⟪f i, f j⟫ := fun i j => by unfold Allocation.off; ring
  have e2 : ∀ i, P.diag w g i * ‖f i‖ ^ 2 =
      P.R * (w i * ‖f i‖ ^ 2) - P.R * g * ‖f i‖ ^ 2 - P.K i * ‖f i‖ ^ 2 -
      (∑ j ∈ univ.erase i, P.Y j i * P.μ j i ^ 2) * ‖f i‖ ^ 2 :=
    fun i => by unfold Allocation.diag; ring
  rw [norm_sum_sq]
  simp only [e1, e2, sum_sub_distrib, ← mul_sum] at off
  linarith only [off, rebates test m]

lemma singles (test : Valid P a d b w g) (pairs : L.Pairs a d b) {f : Fin 4 → H}
    (m : ∀ i, f i ∈ L.space {i}) (z : ∀ i, ⟪f i, L.one⟫ = 0) :
    P.R * g * ‖∑ i, f i‖ ^ 2 +
      (∑ i, w i * (P.r * (1 + 3 * P.A) * ‖residual L i (f i)‖ ^ 2 +
        P.v * (1 - P.A) * energy L i (residual L i (f i)))) ≤
      P.R * ∑ i, w i * (‖f i‖ ^ 2 - ‖L.P (others i) (f i)‖ ^ 2) := by
  have c := sum_le_sum (s := univ) fun i _ => charge pairs (m i) (z i) (test.cost i)
  have e := single_budget test pairs m z
  unfold refunds at e
  simp only [Allocation.W, Allocation.U, mul_add (w _), mul_sub (w _), mul_assoc,
    sum_add_distrib, sum_sub_distrib, ← mul_sum] at c e ⊢
  linarith only [c, e]

end Overlap
end Results.YMSquareBound.Range
