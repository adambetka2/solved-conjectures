module

public import SquareGap.Range.IntegerCosts

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Results.YMSquareBound.Row

namespace Results.YMSquareBound.Range
namespace Overlap

namespace Decodes

variable {m : Data} {n : ℝ} {P : Allocation} {a d : Fin 4 → Fin 4 → ℝ}
  {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ} {g : ℝ} (h : Decodes m n P a d b w g)

lemma total (m : Data) (i j : Fin 4) :
    m.G i j * m.M i j + m.G j i * m.M j i ≤ 20 * N * (m.g * m.R) := by
  have p : ∀ i j, m.G i j * m.M i j ≤ 10 * N * (m.g * m.R) := fun i j => tilt_le i j
  linarith only [p i j, p j i]

include h

lemma credit (i j : Fin 4) :
    ((20 * N * (m.g * m.R) - (m.G i j * m.M i j + m.G j i * m.M j i) : ℕ) : ℝ) =
      20 * n ^ 5 * P.off g i j := by
  rw [Nat.cast_sub (total _ _ _)]
  push_cast
  simp only [h.base, h.G, h.M, h.g, h.R, Allocation.off, Allocation.rebate]
  ring

lemma off_pos (i j : Fin 4) : 0 ≤ P.off g i j := by
  have hp := h.pos
  exact nonneg_of_mul_nonneg_right (by rw [← h.credit]; positivity) (show 0 < 20 * n ^ 5 by positivity)

lemma cross (symm : ∀ i j, m.D i j = m.D j i) {i j : Fin 4} (ij : i ≠ j) :
    (m.C i j : ℝ) = 20 * n ^ 6 * (P.off g i j * d i j) := by
  have sym : ∀ i j, pull m.D m.g m.R m.G m.M i j = pull m.D m.g m.R m.G m.M j i := by
    intro i j
    unfold pull
    rw [symm, add_comm]
  rw [Data.C, mirror_of sym ij, pull, Nat.cast_mul, h.credit, h.d]
  ring

lemma self (i : Fin 4) :
    (m.t i : ℝ) = 20 * n ^ 8 * (P.R * w i) := by
  unfold Data.t top
  push_cast
  rw [h.base, h.R, h.ew]
  ring

lemma fit {v : Fin 4 → ℕ} (symm : ∀ i j, m.D i j = m.D j i) (fit : m.Fits v)
    (sc : ∀ i, P.scale i = v i) {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (ek : m.K i = 20 * N ^ 4 * (m.R * m.g) + m.E i + extra m.G m.M i j k l)
    (ef : flow m.C v i = flow' m.C v i j k l) :
    (∑ j ∈ univ.erase i, P.off g i j * d i j * P.scale j) ≤ P.diag w g i * P.scale i := by
  have hp := h.pos
  have p := fit i
  rw [ek, ef] at p
  have t := (Nat.cast_le (α := ℝ)).mpr p
  unfold flow' extra at t
  push_cast at t
  simp only [h.base, h.cross symm ij, h.cross symm ik, h.cross symm il, h.R, h.g, h.E, h.G, h.M, h.self] at t
  simp only [sc, Allocation.diag, others_sum ij ik il jk jl kl]
  apply le_of_mul_le_mul_left _ (show 0 < 20 * n ^ 8 by positivity)
  linarith only [t]

lemma all {v : Fin 4 → ℕ} (symm : ∀ i j, m.D i j = m.D j i) (fit : m.Fits v)
    (sc : ∀ i, P.scale i = v i) (i : Fin 4) :
    (∑ j ∈ univ.erase i, P.off g i j * d i j * P.scale j) ≤ P.diag w g i * P.scale i := by
  obtain rfl | rfl | rfl | rfl := four_cases i
  · exact h.fit (j := 1) (k := 2) (l := 3) symm fit sc (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl
  · exact h.fit (j := 0) (k := 2) (l := 3) symm fit sc (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl
  · exact h.fit (j := 0) (k := 1) (l := 3) symm fit sc (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl
  · exact h.fit (j := 0) (k := 1) (l := 2) symm fit sc (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl

end Decodes

structure Setup (m : Data) (a b v D r : ℕ) : Prop where
  aN : a ≤ N
  positive : 0 < r
  sum : v + m.g = m.w 0 + m.w 1 + m.w 2 + m.w 3
  split : D + (N + 3 * a) = v
  room : r + (N - a) * (N + 2 * b) = D * N
  R : m.R = D * r
  W : ∀ i, m.W i = m.w i * (r * (N + 3 * a))
  U : ∀ i, m.U i = m.w i * (v * (N - a) * N)

noncomputable def decode (m : Data) (a b v D r : ℕ) (u : Fin 4 → ℕ) : Allocation where
  A := a / (N : ℝ)
  B := b / (N : ℝ)
  v := v / (N : ℝ)
  D := D / (N : ℝ)
  r := r / (N : ℝ) ^ 2
  K := fun i => m.E i / (20 * (N : ℝ) ^ 8)
  scale := fun i => u i
  Y := fun i j => m.G i j / (20 * (N : ℝ) ^ 4)
  μ := fun i j => m.M i j / (N : ℝ)

namespace Setup

variable {m : Data} {a b v D r : ℕ} (s : Setup m a b v D r)

include s

lemma exact_decode (u : Fin 4 → ℕ) :
    Decodes m N (decode m a b v D r u) (fun i j => m.A i j / (N : ℝ)) (fun i j => m.D i j / (N : ℝ))
      (fun i j k => m.B i j k / (N : ℝ)) (fun i => m.w i / (N : ℝ)) (m.g / (N : ℝ)) := by
  have p := N_pos
  refine ⟨p, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; field_simp
  · intro i j; field_simp
  · intro i j k; field_simp
  · intro i; field_simp
  · field_simp
  · rw [s.R, Nat.cast_mul]
    simp only [decode, Allocation.R]
    field_simp
  · intro i
    rw [s.W]
    push_cast
    simp only [decode, Allocation.W]
    field_simp
  · intro i
    rw [s.U, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub s.aN]
    simp only [decode, Allocation.U]
    field_simp
  · intro i j
    simp only [decode]
    field_simp
  · intro i j
    simp only [decode]
    field_simp
  · intro i
    simp only [decode]
    field_simp

lemma valid {u : Fin 4 → ℕ} (ha : ∀ i j, i ≠ j → m.A i j ≤ a)
    (hb : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → m.B i j k ≤ b)
    (hw : ∀ i, m.w i ≤ N) (symm : ∀ i j, m.D i j = m.D j i)
    (hu : ∀ i, 0 < u i) (fit : m.Fits u) :
    Valid (decode m a b v D r u) (fun i j => m.A i j / (N : ℝ)) (fun i j => m.D i j / (N : ℝ))
      (fun i j l => m.B i j (last i j l) / (N : ℝ)) (fun i => m.w i / (N : ℝ)) (m.g / (N : ℝ)) := by
  have dec := s.exact_decode u
  have p := N_pos
  have pp := s.positive
  have dp : 0 < D := Nat.pos_of_mul_pos_right (show 0 < D * N by rw [← s.room]; omega)
  refine ⟨⟨by simp only [decode]; positivity, (div_le_one p).mpr (Nat.cast_le.mpr s.aN)⟩,
    by simp only [decode]; positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, dec.costs, ?_,
    fun i j _ => dec.off_pos i j, fun i => Nat.cast_pos.mpr (hu i), ?_, dec.all symm fit (fun _ => rfl)⟩
  · exact fun i j ij => div_le_div_of_nonneg_right (Nat.cast_le.mpr (ha i j ij)) p.le
  · intro i j l ij il jl
    obtain ⟨ki, kj, _⟩ := last_spec i j l ij il jl
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb _ _ _ ij ki kj)) p.le
  · exact fun i => ⟨by positivity, (div_le_one p).mpr (Nat.cast_le.mpr (hw i))⟩
  · simp only [decode]
    constructor <;> positivity
  · have c := congrArg (Nat.cast (R := ℝ)) s.split
    push_cast at c
    simp only [decode]
    field_simp
    linarith only [c]
  · have c := congrArg (Nat.cast (R := ℝ)) s.room
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub s.aN] at c
    push_cast at c
    simp only [decode]
    field_simp
    linarith only [c]
  · have c := congrArg (Nat.cast (R := ℝ)) s.sum
    push_cast at c
    simp only [decode, Fin.sum_univ_four]
    field_simp
    linarith only [c]
  · intro i j
    simp only [decode]
    positivity
  · intro i j
    rw [symm]

end Setup

end Overlap
end Results.YMSquareBound.Range
