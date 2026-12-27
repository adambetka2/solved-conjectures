module

public import SquareGap.Range.EnergyBudget

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Results.YMSquareBound.Row

namespace Results.YMSquareBound.Range
namespace Overlap

structure Data where
  A : Fin 4 → Fin 4 → ℕ
  D : Fin 4 → Fin 4 → ℕ
  B : Fin 4 → Fin 4 → Fin 4 → ℕ
  w : Fin 4 → ℕ
  g : ℕ
  R : ℕ
  W : Fin 4 → ℕ
  U : Fin 4 → ℕ

namespace Data
variable (m : Data)

def G := gain m.W (fun i _ => m.U i)

def M := tilt m.D m.g m.R m.G

def E := bill m.A m.D m.B m.w m.R m.W (fun i _ => m.U i)

def C := mirror (pull m.D m.g m.R m.G m.M)

def K := load m.g m.R m.G m.M m.E

def t := top m.w m.R

def Fits (v : Fin 4 → ℕ) : Prop := ∀ i, flow m.C v i + m.K i * v i ≤ m.t i * v i

end Data

structure Decodes (m : Data) (n : ℝ) (P : Allocation) (a d : Fin 4 → Fin 4 → ℝ)
    (b : Fin 4 → Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ) (g : ℝ) : Prop where
  pos : 0 < n
  base : (N : ℝ) = n
  a : ∀ i j, (m.A i j : ℝ) = n * a i j
  d : ∀ i j, (m.D i j : ℝ) = n * d i j
  b : ∀ i j k, (m.B i j k : ℝ) = n * b i j k
  ew : ∀ i, (m.w i : ℝ) = n * w i
  g : (m.g : ℝ) = n * g
  R : (m.R : ℝ) = n ^ 3 * P.R
  W : ∀ i, (m.W i : ℝ) = n ^ 4 * P.W (w i)
  U : ∀ i, (m.U i : ℝ) = n ^ 4 * P.U (w i)
  G : ∀ i j, (m.G i j : ℝ) = 20 * n ^ 4 * P.Y i j
  M : ∀ i j, (m.M i j : ℝ) = n * P.μ i j
  E : ∀ i, (m.E i : ℝ) = 20 * n ^ 8 * P.K i

namespace Decodes

variable {m : Data} {n : ℝ} {P : Allocation} {a d : Fin 4 → Fin 4 → ℝ}
  {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ} {g : ℝ} (h : Decodes m n P a d b w g)

include h

lemma coefficient (i j k l j₁ j₂ k₁ k₂ l₁ l₂ : Fin 4)
    (e : m.E i = chain m.A m.D m.B m.w m.R m.W i j k l +
      (pair m.D m.B (fun i _ => m.U i) i j j₁ j₂ + pair m.D m.B (fun i _ => m.U i) i k k₁ k₂ +
      pair m.D m.B (fun i _ => m.U i) i l l₁ l₂)) :
    P.K i = chainReal a d b (P.R * w i) (P.W (w i)) i j k l +
      (pairReal d b (P.U (w i)) i j j₁ j₂ + pairReal d b (P.U (w i)) i k k₁ k₂ +
      pairReal d b (P.U (w i)) i l l₁ l₂) := by
  have p := h.pos
  have r := congrArg (Nat.cast (R := ℝ)) e
  unfold chain pair at r
  push_cast at r
  simp only [h.E, h.base, h.R, h.ew, h.W, h.U, h.a, h.d, h.b] at r
  apply mul_left_cancel₀ (by positivity : 20 * n ^ 8 ≠ 0)
  rw [r]
  unfold chainReal pairReal
  ring

lemma savings {i j : Fin 4} {x y : ℕ} (e : m.G i j = x * m.W i + y * m.U i) :
    P.Y i j = (x : ℝ) / 20 * P.W (w i) + (y : ℝ) / 20 * P.U (w i) := by
  have p := h.pos
  have r := congrArg (Nat.cast (R := ℝ)) e
  push_cast at r
  rw [h.G, h.W, h.U] at r
  apply mul_left_cancel₀ (by positivity : 20 * n ^ 4 ≠ 0)
  rw [r]
  ring

lemma nonneg {x : ℝ} {k : ℕ} (e : (k : ℝ) = n * x) : 0 ≤ x := by
  exact nonneg_of_mul_nonneg_right (by rw [← e]; positivity) h.pos

lemma costs (i : Fin 4) :
    Layers.Cost a d (fun i j l => b i j (last i j l)) (P.R * w i) (P.W (w i))
      (fun _ => P.U (w i)) i (P.K i) (P.Y i) := by
  have p := h.pos
  have d0 : ∀ i j, 0 ≤ d i j := fun i j => h.nonneg (h.d i j)
  have r0 : 0 ≤ P.R := nonneg_of_mul_nonneg_right (by rw [← h.R]; positivity) (show 0 < n ^ 3 by positivity)
  have x0 : ∀ i, 0 ≤ P.R * w i := fun i => mul_nonneg r0 (h.nonneg (h.ew i))
  have w0 : ∀ i, 0 ≤ P.W (w i) := fun i =>
    nonneg_of_mul_nonneg_right (by rw [← h.W]; positivity) (show 0 < n ^ 4 by positivity)
  have u0 : ∀ i, 0 ≤ P.U (w i) := fun i =>
    nonneg_of_mul_nonneg_right (by rw [← h.U]; positivity) (show 0 < n ^ 4 by positivity)
  obtain rfl | rfl | rfl | rfl := four_cases i
  · refine cost_row (j := 1) (k := 2) (l := 3) (kj := 2) (lj := 3)
      (kk := 1) (lk := 3) (kl := 1) (ll := 2) d0 (x0 _) (w0 _) (fun _ _ => u0 _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (h.coefficient 0 1 2 3 2 3 1 3 1 2 rfl) ?_
    intro y
    rw [others_sum (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h.savings (i := 0) (j := 1) (x := 20) (y := 42) (by simp [Data.G, gain, pick]; ring),
      h.savings (i := 0) (j := 2) (x := 20) (y := 21) (by simp [Data.G, gain, pick]),
      h.savings (i := 0) (j := 3) (x := 0) (y := 0) (by simp [Data.G, gain, pick])]
    push_cast
    ring
  · refine cost_row (j := 0) (k := 2) (l := 3) (kj := 2) (lj := 3)
      (kk := 0) (lk := 3) (kl := 0) (ll := 2) d0 (x0 _) (w0 _) (fun _ _ => u0 _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (h.coefficient 1 0 2 3 2 3 0 3 0 2 rfl) ?_
    intro y
    rw [others_sum (i := 1) (j := 0) (k := 2) (l := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h.savings (i := 1) (j := 0) (x := 20) (y := 42) (by simp [Data.G, gain, pick]; ring),
      h.savings (i := 1) (j := 2) (x := 20) (y := 21) (by simp [Data.G, gain, pick]),
      h.savings (i := 1) (j := 3) (x := 0) (y := 0) (by simp [Data.G, gain, pick])]
    push_cast
    ring
  · refine cost_row (j := 0) (k := 1) (l := 3) (kj := 1) (lj := 3)
      (kk := 0) (lk := 3) (kl := 1) (ll := 0) d0 (x0 _) (w0 _) (fun _ _ => u0 _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (h.coefficient 2 0 1 3 1 3 0 3 1 0 rfl) ?_
    intro y
    rw [others_sum (i := 2) (j := 0) (k := 1) (l := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h.savings (i := 2) (j := 0) (x := 20) (y := 21) (by simp [Data.G, gain, pick]),
      h.savings (i := 2) (j := 1) (x := 20) (y := 42) (by simp [Data.G, gain, pick]; ring),
      h.savings (i := 2) (j := 3) (x := 0) (y := 0) (by simp [Data.G, gain, pick])]
    push_cast
    ring
  · refine cost_row (j := 0) (k := 1) (l := 2) (kj := 2) (lj := 1)
      (kk := 2) (lk := 0) (kl := 1) (ll := 0) d0 (x0 _) (w0 _) (fun _ _ => u0 _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (h.coefficient 3 0 1 2 2 1 2 0 1 0 rfl) ?_
    intro y
    rw [others_sum (i := 3) (j := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h.savings (i := 3) (j := 0) (x := 20) (y := 0) (by simp [Data.G, gain, pick]),
      h.savings (i := 3) (j := 1) (x := 20) (y := 21) (by simp [Data.G, gain, pick]),
      h.savings (i := 3) (j := 2) (x := 0) (y := 42) (by simp [Data.G, gain, pick]; ring)]
    push_cast
    ring

end Decodes
end Overlap
end Results.YMSquareBound.Range
