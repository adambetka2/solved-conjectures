module

public import HigherMetrics.Statement
public import HigherOrderPDE.Engine.SpencerBound

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov Gromov.Jets Gromov.Jets.RealChart
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherMetrics

section FormulaHelpers

variable {n : ℕ} {O : Set (Space n)}

def formulaSum {S : Type} {pt : O} :
    List (Formula (calculus pt) S) → Formula (calculus pt) S
  | [] => .zero
  | f :: fs => .add f (formulaSum fs)

lemma formulaSum_value {S : Type} {pt : O} (fs : List (Formula (calculus pt) S))
    (x : O) (z : Jet n S ℝ) :
    (formulaSum fs).value x z = (fs.map (fun f => f.value x z)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [formulaSum, Formula.value, ih]

lemma formulaSum_bound {S : Type} {pt : O} (fs : List (Formula (calculus pt) S)) {r : ℕ}
    (h : ∀ f ∈ fs, f.bound ≤ r) : (formulaSum fs).bound ≤ r := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    simp only [formulaSum, Formula.bound, max_le_iff]
    exact ⟨h f (List.mem_cons_self ..), ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

lemma deg_miOfTuple {d : ℕ} (I : Fin d → Fin n) : deg (miOfTuple I) = d := by
  unfold deg miOfTuple
  rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
    hij (h1.symm.trans h2))]
  have huniv : Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter fun k : Fin d => I k = i) =
      Finset.univ := by
    ext k
    simp
  rw [huniv, Finset.card_univ, Fintype.card_fin]

lemma miOfTuple_ne_zero {d : ℕ} (hd : 0 < d) (I : Fin d → Fin n) : miOfTuple I ≠ 0 := by
  intro h
  have := deg_miOfTuple I
  rw [h] at this
  simp [deg] at this
  omega

def higherOrderTerm {S : Type} (hO : IsOpen O) (pt : O) (s : S) (a : MI n)
    (c : O → ℝ) (hc : Smooth pt c) : Formula (calculus pt) S :=
  Formula.term s a (lift pt c) (lift_regular hc hO)

lemma higherOrderTerm_bound {S : Type} (hO : IsOpen O) (pt : O) (s : S) (a : MI n)
    (c : O → ℝ) (hc : Smooth pt c) : (higherOrderTerm hO pt s a c hc).bound = deg a := rfl

lemma higherOrderTerm_value {S : Type} (hO : IsOpen O) (pt : O) (s : S) (a : MI n)
    (c : O → ℝ) (hc : Smooth pt c) (x : O) (z : Jet n S ℝ) :
    (higherOrderTerm hO pt s a c hc).value x z = c x * z s a := by
  simp [higherOrderTerm, Formula.value, lift_zero hc hO]

lemma higherOrderTerm_const_zero {S : Type} (hO : IsOpen O) (pt : O) (s s' : S)
    {a : MI n} (ha : a ≠ 0) (c : O → ℝ) (hc : Smooth pt c) (x : O) :
    (higherOrderTerm hO pt s a c hc).value x (spike s' 0) = 0 := by
  rw [higherOrderTerm_value]
  simp [spike, ha]

lemma smooth_scaled_lift {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth pt (X r))
    (c : ℝ) (r : Fin q) (a : MI n) :
    Smooth pt (fun y => c * lift pt (X r) y a) :=
  fun y => contDiffAt_const.mul ((lift_regular (hX r) hO).1 a y)

def psiMFormulaRow {q m : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth pt (X r))
    (s : SlotM n m) : Formula (calculus pt) (Fin q) :=
  let d := s.1.1 + 1
  let c : ℝ := (Nat.factorial (2 * d) : ℝ)⁻¹
  let perms := (Finset.univ : Finset (Equiv.Perm (Fin (2 * d)))).toList
  formulaSum (perms.map fun σ =>
    formulaSum ((List.finRange q).map fun r =>
      Formula.add
        (higherOrderTerm hO pt r (miOfTuple (rightHalf s.2 σ))
          (fun y => c * lift pt (X r) y (miOfTuple (leftHalf s.2 σ)))
          (smooth_scaled_lift hO pt X hX c r _))
        (higherOrderTerm hO pt r (miOfTuple (leftHalf s.2 σ))
          (fun y => c * lift pt (X r) y (miOfTuple (rightHalf s.2 σ)))
          (smooth_scaled_lift hO pt X hX c r _))))

lemma psiMFormulaRow_bound {q m : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth pt (X r)) (s : SlotM n m) :
    (psiMFormulaRow hO pt X hX s).bound ≤ m := by
  unfold psiMFormulaRow
  refine formulaSum_bound _ fun f hf => ?_
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hf
  refine formulaSum_bound _ fun g hg => ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
  simp only [Formula.bound, higherOrderTerm_bound, deg_miOfTuple, max_le_iff]
  have hd : s.1.1 + 1 ≤ m := s.1.isLt
  exact ⟨hd, hd⟩

lemma psiMFormulaRow_const {q m : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth pt (X r)) (s : SlotM n m) (x : O) (r' : Fin q) :
    (psiMFormulaRow hO pt X hX s).value x (spike r' 0) = 0 := by
  unfold psiMFormulaRow
  rw [formulaSum_value]
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hf
  rw [formulaSum_value]
  refine List.sum_eq_zero fun w hw => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
  simp only [Formula.value]
  rw [higherOrderTerm_const_zero hO pt r r' (miOfTuple_ne_zero (Nat.succ_pos _) _),
    higherOrderTerm_const_zero hO pt r r' (miOfTuple_ne_zero (Nat.succ_pos _) _), add_zero]

lemma psiMFormulaRow_value_lift {q m : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth pt (X r))
    (U : Fin q → O → ℝ) (s : SlotM n m) (x : O) :
    (psiMFormulaRow hO pt X hX s).value x (liftAll pt U x) =
      linPsiMChart pt m X U x s := by
  unfold psiMFormulaRow linPsiMChart
  rw [formulaSum_value, List.map_map]
  have hinner (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) :
      (formulaSum ((List.finRange q).map fun r =>
        Formula.add
          (higherOrderTerm hO pt r (miOfTuple (rightHalf s.2 σ))
            (fun y => (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
              lift pt (X r) y (miOfTuple (leftHalf s.2 σ)))
            (smooth_scaled_lift hO pt X hX _ r _))
          (higherOrderTerm hO pt r (miOfTuple (leftHalf s.2 σ))
            (fun y => (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
              lift pt (X r) y (miOfTuple (rightHalf s.2 σ)))
            (smooth_scaled_lift hO pt X hX _ r _)))).value x (liftAll pt U x) =
      (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
        ∑ r : Fin q,
          (lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
            lift pt (U r) x (miOfTuple (rightHalf s.2 σ)) +
           lift pt (U r) x (miOfTuple (leftHalf s.2 σ)) *
            lift pt (X r) x (miOfTuple (rightHalf s.2 σ))) := by
    rw [formulaSum_value, List.map_map, Finset.mul_sum, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, Formula.value, higherOrderTerm_value, liftAll]
    ring
  have hmap : ((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).toList.map
      ((fun f => f.value x (liftAll pt U x)) ∘ fun σ =>
        formulaSum ((List.finRange q).map fun r =>
          Formula.add
            (higherOrderTerm hO pt r (miOfTuple (rightHalf s.2 σ))
              (fun y => (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
                lift pt (X r) y (miOfTuple (leftHalf s.2 σ)))
              (smooth_scaled_lift hO pt X hX _ r _))
            (higherOrderTerm hO pt r (miOfTuple (leftHalf s.2 σ))
              (fun y => (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
                lift pt (X r) y (miOfTuple (rightHalf s.2 σ)))
              (smooth_scaled_lift hO pt X hX _ r _))))).sum =
      ∑ σ : Equiv.Perm (Fin (2 * (s.1.1 + 1))),
        (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
          ∑ r : Fin q,
            (lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
              lift pt (U r) x (miOfTuple (rightHalf s.2 σ)) +
             lift pt (U r) x (miOfTuple (leftHalf s.2 σ)) *
              lift pt (X r) x (miOfTuple (rightHalf s.2 σ))) := by
    trans ((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).toList.map fun σ =>
        (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
          ∑ r : Fin q,
            (lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
              lift pt (U r) x (miOfTuple (rightHalf s.2 σ)) +
             lift pt (U r) x (miOfTuple (leftHalf s.2 σ)) *
              lift pt (X r) x (miOfTuple (rightHalf s.2 σ)))).sum
    · congr 1
      exact List.map_congr_left fun σ _ => hinner σ
    · rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hmap, ← Finset.mul_sum]

end FormulaHelpers

lemma slotM_card (n m : ℕ) : Fintype.card (SlotM n m) = higherThreshold n m := by
  rw [Fintype.card_sigma, higherThreshold]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact HigherOrderPDE.Waring.symSlotP_card n (2 * (j.1 + 1))

theorem psiM_no_right_inverse_le_threshold : TargetPsiMLowerBound := by
  intro n m q hn hm hq O hO pt X hX
  rintro ⟨R, hinv⟩
  have hne : Nonempty (SlotM n m) :=
    ⟨⟨⟨0, hm⟩, symOfTuple fun _ => ⟨0, hn⟩⟩⟩
  have hlt := chart_spencer_lower_bound (r := m) hO pt
    (psiMFormulaRow hO pt X hX)
    (psiMFormulaRow_bound hO pt X hX)
    (psiMFormulaRow_const hO pt X hX)
    R
    (by
      intro h hh x s
      rw [psiMFormulaRow_value_lift hO pt X hX _ s x]
      exact hinv h hh x s)
  rw [slotM_card, Fintype.card_fin] at hlt
  omega

end HigherMetrics
end
