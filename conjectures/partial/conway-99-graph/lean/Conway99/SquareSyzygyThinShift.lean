module

public import Conway99.SquareSyzygyThinMaximum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
local notation "A" => G.adjMatrix ℚ
local notation "𝓛" => G.neighborFinset
local notation "Ω" => eigenspaceE G
local notation "Γ" => triangleFringe G
local notation "𝓒" => fringeGraph G
variable {f : V → ℚ} {w : circuit G x u y v}

lemma squareSyzygy_thin_shift (p : SquareSyzygyThin G H) {c : ℚ}
    (b : ∀ i ∈ H, 4 * f i + ∑ j ∈ H ∩ (𝓛) i, f j = 8 * c) :
    ∀ i ∈ H, |f i - c| ≤ |c| := by
  let z : V → ℚ := fun i => |f i - c| - |c|
  have a (i) (m : i ∈ H) : 4 * z i ≤ ∑ j ∈ H ∩ (𝓛) i, z j := by
    let B := H ∩ (𝓛) i
    have d : 0 ≤ 4 - (B.card : ℚ) := sub_nonneg.mpr (by exact_mod_cast (p i m).1)
    have t : 4 * (f i - c) = (4 - (B.card : ℚ)) * c - ∑ j ∈ B, (f j - c) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      have e : 4 * f i + ∑ j ∈ B, f j = 8 * c := b i m
      linarith
    have w := (congrArg abs t).le.trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg d,abs_of_pos (show (0:ℚ) < 4 by norm_num)] at w
    have v := abs_sum_le_sum_abs (fun j => f j - c) B
    change 4 * (|f i - c| - |c|) ≤ ∑ j ∈ B, (|f j - c| - |c|)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  exact fun i m => sub_nonpos.mp (squareSyzygy_thin_maximum p a i m)

lemma squareSyzygy_thin_nonnegative (p : SquareSyzygyThin G H)
    (q : ∀ i ∉ H, f i = 0) {c : ℚ} (e : 0 ≤ c)
    (b : ∀ i, ∑ j ∈ (𝓛) i, f j = c - 4 * f i) :
    ∀ i, 0 ≤ f i := by
  have t (i) (_ : i ∈ H) : 4 * f i + ∑ j ∈ H ∩ (𝓛) i, f j = 8 * (c/8) := by
    have a : ∑ j ∈ H ∩ (𝓛) i, f j = ∑ j ∈ (𝓛) i, f j :=
      sum_subset inter_subset_right fun j m k => q j fun u => k (mem_inter.mpr ⟨u,m⟩)
    rw [a,b]
    ring
  intro i
  by_cases a : i ∈ H
  · have l := squareSyzygy_thin_shift p t i a
    rw [abs_of_nonneg (show 0 ≤ c/8 by positivity)] at l
    linarith [(abs_le.mp l).1]
  rw [q i a]

end Conway99.Correspondence
