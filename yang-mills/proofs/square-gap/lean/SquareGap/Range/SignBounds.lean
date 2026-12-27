module

public import SquareGap.Range.SignSum
public import SquareGap.Range.SignTable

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
def pick (s : Port → Bool) (i : Fin 4) : Letter := (s (i,true), s (i,false))

def bits (D : Finset Port) (i : Fin 4) : Letter := pick (fun p => decide (p ∈ D)) i

def spread : Letter × Letter × Letter × Letter ≃ (Port → Bool) where
  toFun := fun ⟨a,b,c,d⟩ p =>
    let x := ![a,b,c,d] p.1
    if p.2 then x.1 else x.2
  invFun := fun s => (pick s 0, pick s 1, pick s 2, pick s 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by
    intro s
    funext ⟨i,t⟩
    fin_cases i <;> cases t <;> rfl

theorem sig_real (b : Bool) : (sig b : ℝ) = spin b := by
  cases b <;> simp [sig,spin]

theorem chi_pair {e : Pair} (he : e ∈ pairs) (s : Port → Bool) :
    chi s (ports e) = spin (s e.1) * spin (s e.2) := by
  have h := (mem_filter.mp he).2
  have hn : e.1 ≠ e.2 := fun hh => (ne_of_lt h) (congrArg Prod.fst hh)
  simp [chi, ports, hn]

theorem chi_digits (D : Finset Port) (s : Port → Bool) :
    chi s D = ∏ i : Fin 4, (digit (bits D i) (pick s i) : ℝ) := by
  rw [chi_univ, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : (i,true) ∈ D <;> by_cases k : (i,false) ∈ D <;>
    simp [digit, bits, pick, sig_real, h, k]

theorem block_prod (s : Port → Bool) (i j : Fin 4) :
    (∏ t : Bool, ∏ u : Bool,
      (1 + rate * (spin (s (i,t)) * spin (s (j,u))))) =
      (block (pick s i) (pick s j) : ℝ) / 100 ^ 4 := by
  simp only [Fintype.prod_bool, block, pick, pairCost, Int.cast_mul, Int.cast_add,
    Int.cast_ofNat, sig_real]
  have h (x : ℝ) : 1 + rate * x = (100 + 23 * x) / 100 := by unfold rate; ring
  simp_rw [h, div_mul_div_comm]
  norm_num

theorem mass_prod (s : Port → Bool) :
    (∏ e ∈ pairs, (1 + rate * chi s (ports e))) =
      (mass (pick s 0) (pick s 1) (pick s 2) (pick s 3) : ℝ) / 100 ^ 24 := by
  refine Eq.trans (prod_congr (s₂ := pairs) (g := fun e =>
    1 + rate * (spin (s e.1) * spin (s e.2))) rfl fun e he => by rw [chi_pair he]) ?_
  have h : (∏ e ∈ pairs, (1 + rate * (spin (s e.1) * spin (s e.2)))) =
      ∏ i : Fin 4, ∏ j : Fin 4, if i < j then
        (block (pick s i) (pick s j) : ℝ) / 100 ^ 4 else 1 := by
    simp only [pairs, prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [Finset.prod_comm]
    refine prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, block_prod]
    simp [hij]
  rw [h]
  norm_num [Fin.prod_univ_four, mass, div_mul_div_comm, mul_assoc]

theorem four_eq (i : Letter) (f : Letter → ℤ) :
    (four i f : ℝ) = ∑ a : Letter, (digit i a : ℝ) * (f a : ℝ) := by
  simp only [four, Fintype.sum_prod_type, Fintype.sum_bool, Int.cast_add, Int.cast_mul]
  abel

theorem W_exact (D : Finset Port) :
    W pairs D = (total (bits D 0) (bits D 1) (bits D 2) (bits D 3) : ℝ) / denom := by
  unfold W
  rw [← spread.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Letter), total, four_eq, mul_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun c _ => ?_
  refine sum_congr rfl fun d _ => ?_
  rw [chi_digits, Fin.prod_univ_four, mass_prod]
  change ((digit _ a : ℝ) * (digit _ b : ℝ) * (digit _ c : ℝ) * (digit _ d : ℝ) *
    ((mass a b c d : ℝ) / 100 ^ 24)) / 256 = _
  unfold denom
  push_cast
  ring

def separate (D : Finset Port) : Bool :=
  sep (bits D 0) && sep (bits D 1) && sep (bits D 2) && sep (bits D 3)

theorem bits_card (D : Finset Port) :
    size (bits D 0) + size (bits D 1) + size (bits D 2) + size (bits D 3) = D.card := by
  have hh : (∑ p : Port, if p ∈ D then (1 : ℕ) else 0) = D.card := by
    rw [sum_boole]
    simp
  rw [Fintype.sum_prod_type, Fin.sum_univ_four] at hh
  simp only [Fintype.sum_bool] at hh
  simpa [size, bits, pick] using hh

theorem separate_ports {e : Pair} (he : e ∈ pairs) : separate (ports e) = true := by
  have h : e.1.1 < e.2.1 := (mem_filter.mp he).2
  have ht (i : Fin 4) : sep (bits (ports e) i) = true := by
    simp [bits, pick, sep, ports]
    grind
  simp [separate, ht]

theorem test_D (D : Finset Port) :
    bounds D.card (separate D) (total (bits D 0) (bits D 1) (bits D 2) (bits D 3)) = true := by
  have h (a b c d : Letter) : test a b c d = true :=
    test_all a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2
  simpa only [test, bits_card, separate] using h (bits D 0) (bits D 1) (bits D 2) (bits D 3)

theorem W_bounds (D : Finset Port) :
    if D.card = 0 then 2170 ≤ 1000 * W pairs D ∧ 1000 * W pairs D ≤ 2171
    else if D.card = 2 then
      (if separate D then 1421 else 1333) ≤ 1000 * W pairs D ∧ 1000 * W pairs D ≤ 1422
    else if D.card = 4 then 1078 ≤ 1000 * W pairs D ∧ 1000 * W pairs D ≤ 1109
    else 1000 * W pairs D ≤ 894 := by
  rw [W_exact, ← mul_div_assoc]
  have h := test_D D
  have hd : (0 : ℝ) < denom := by norm_num [denom]
  simp only [bounds, beq_iff_eq] at h
  split_ifs at * <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [le_div_iff₀ hd, div_le_iff₀ hd] <;> exact_mod_cast h

end Results.YMSquareBound.Range.Count
