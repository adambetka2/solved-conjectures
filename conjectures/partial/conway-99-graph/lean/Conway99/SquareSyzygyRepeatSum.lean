module

public import Conway99.SquareSyzygyRepeatBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

lemma squareSyzygy_root_reindex (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (f : V → ℤ) :
    (∑ i, ∑ z ∈ squareSyzygyRootPairs G g t i, f z.1) =
    ∑ i, ((squareSyzygyRootPairs G g t i).card : ℤ) * f i := by
  classical
  have a (i : V) : ((squareSyzygyRootPairs G g t i).card : ℤ) * f i =
      ∑ _ ∈ squareSyzygyRootPairs G g t i, f i := by simp
  simp_rw [a,squareSyzygyRootPairs,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have s : SquareSyzygyLevel G g t j i k ↔ SquareSyzygyLevel G g t i j k :=
    ⟨SquareSyzygyLevel.flip,SquareSyzygyLevel.flip⟩
  simp [s]

lemma squareSyzygy_root_mirror (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (f : V → ℤ) :
    (∑ i, ∑ z ∈ squareSyzygyRootPairs G g t i, f z.2) =
    ∑ i, ((squareSyzygyRootPairs G g t i).card : ℤ) * f i := by
  classical
  rw [← squareSyzygy_root_reindex]
  apply sum_congr rfl
  intro i _
  simp_rw [squareSyzygyRootPairs,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have s : SquareSyzygyLevel G g t i k j ↔ SquareSyzygyLevel G g t i j k :=
    ⟨SquareSyzygyLevel.swap,SquareSyzygyLevel.swap⟩
  simp [s]

lemma squareSyzygy_repeat_sum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : SquareSyzygyOffGrids G g t) :
    (∑ i, (((R₀) i).card : ℤ) * ((2 - (r₀) i) * (d₀) i)) ≤
      8 * ∑ i, (((R₀) i).card : ℤ) * (r₀) i := by
  have a : (∑ i, ∑ _ ∈ (R₀) i, (2 - (r₀) i) * (d₀) i) ≤
      ∑ i, ∑ z ∈ (R₀) i, 4 * ((r₀) z.1 + (r₀) z.2) := by
    refine sum_le_sum fun i _ => sum_le_sum ?_
    rintro ⟨j,k⟩ m
    exact (squareSyzygy_root_pair.mp m).repeat_bound h p q
  simp only [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    squareSyzygy_root_reindex,squareSyzygy_root_mirror] at a
  omega

end Conway99.Correspondence
