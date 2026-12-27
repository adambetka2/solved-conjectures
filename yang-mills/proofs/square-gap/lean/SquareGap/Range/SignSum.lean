module

public import SquareGap.Range.CycleTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Count
open scoped symmDiff

def spin (s : Bool) : ℝ := if s then -1 else 1

def chi (s : Port → Bool) (D : Finset Port) : ℝ := ∏ p ∈ D, spin (s p)

theorem spin_sq (s : Bool) : spin s ^ 2 = 1 := by cases s <;> norm_num [spin]

theorem chi_univ (s : Port → Bool) (D : Finset Port) :
    chi s D = ∏ p, if p ∈ D then spin (s p) else 1 := by
  rw [← prod_filter]
  simp [chi]

theorem chi_symm (s : Port → Bool) (D E : Finset Port) :
    chi s (D ∆ E) = chi s D * chi s E := by
  rw [chi_univ, chi_univ, chi_univ, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ D <;> by_cases he : p ∈ E <;>
    simp [mem_symmDiff, hp, he, ← sq, spin_sq]

theorem chi_sq (s : Port → Bool) (D : Finset Port) : chi s D ^ 2 = 1 := by
  rw [sq, ← chi_symm]
  simp [chi]

theorem chi_sum (D : Finset Port) :
    (∑ s : Port → Bool, chi s D) = if D = ∅ then (256 : ℝ) else 0 := by
  simp_rw [chi_univ]
  rw [← Fintype.prod_sum (κ := fun _ : Port => Bool)
    (fun p t => if p ∈ D then spin t else 1)]
  split_ifs with h
  · subst D
    norm_num [Fintype.sum_bool, Port, Fintype.card_prod]
  obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp h
  exact prod_eq_zero (mem_univ p) (by simp [spin, hp])

@[simp] theorem mem_parity {I J : Type*} [Fintype J] [DecidableEq J]
    {f : I → Finset J} {X : Finset I} {j : J} :
    j ∈ parity f X ↔ Odd (X.filter fun i => j ∈ f i).card := by
  classical
  simp [parity, oddAt]

theorem prod_chi (s : Port → Bool) (Y : Finset Pair) :
    (∏ i ∈ Y, chi s (ports i)) = chi s (parity ports Y) := by
  simp_rw [chi_univ]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun p _ => ?_
  rw [← prod_filter, prod_const]
  cases hs : s p
  · simp [spin]
  simp only [spin, ite_true, mem_parity]
  rcases Nat.even_or_odd (Y.filter fun i => p ∈ ports i).card with he|ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), he.neg_one_pow]
  rw [ite_eq_left ho, ho.neg_one_pow]

def W (A : Finset Pair) (D : Finset Port) : ℝ :=
  (∑ s : Port → Bool, chi s D * ∏ i ∈ A, (1 + rate * chi s (ports i))) / 256

theorem W_sum (A : Finset Pair) (D : Finset Port) :
    W A D = ∑ Y ∈ A.powerset with parity ports Y = D, rate ^ Y.card := by
  unfold W
  simp_rw [prod_one_add, prod_mul_distrib, prod_chi, prod_const, mul_sum]
  rw [sum_comm, sum_div, sum_filter]
  refine sum_congr rfl fun Y _ => ?_
  simp_rw [mul_left_comm (chi _ D), ← chi_symm, ← mul_sum, chi_sum]
  by_cases h : parity ports Y = D
  · simp [h]
  have hn : D ∆ parity ports Y ≠ ∅ := by
    simpa [symmDiff_eq_bot, eq_comm] using h
  simp [hn,h]

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem W_mono {A B : Finset Pair} (h : A ⊆ B) (D : Finset Port) : W A D ≤ W B D := by
  rw [W_sum, W_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (powerset_mono.mpr h))
    fun _ _ _ => pow_nonneg rate_pos.le _

theorem W_delete {A : Finset Pair} {e : Pair} (he : e ∈ A) (D : Finset Port) :
    (1 - rate ^ 2) * W (A.erase e) D = W A D - rate * W A (D ∆ ports e) := by
  unfold W
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [chi_symm, ← mul_prod_erase A (fun i => 1 + rate * chi s (ports i)) he]
  generalize chi s D = c
  generalize (∏ i ∈ A.erase e, (1 + rate * chi s (ports i))) = a
  linear_combination rate ^ 2 * c * a * (chi_sq s (ports e))

end Results.YMSquareBound.Range.Count
