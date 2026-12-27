module

public import MassGap.ScaleAnomaly.CouplingStep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings

namespace YMMassGap.ScaleAnomaly

section CouplingComparison

def changeCount {L T : ℕ} {ι : Type*} [DecidableEq ι] (o : ι) (q : Plaq4 L T → ι) : ℕ :=
  ∑ a, if q a ≠ o then 1 else 0

lemma changeCount_equiv {L T : ℕ} {ι : Type*} [DecidableEq ι] (o : ι) (q : Plaq4 L T → ι)
    (E : Plaq4 L T ≃ Plaq4 L T) : changeCount o (q ∘ E) = changeCount o q :=
  E.sum_comp fun a => if q a ≠ o then 1 else 0

variable {L M : ℕ} [NeZero L] [NeZero (2 * M)]

def crossCount {ι : Type*} [DecidableEq ι] (hM : 2 ≤ M) (o : ι) (q : Plaq4 L (2 * M) → ι) : ℕ :=
  ∑ j, if q (crossPlaq hM j) ≠ o then 1 else 0

lemma changeCount_split {ι : Type*} [DecidableEq ι] (hM : 2 ≤ M) (o : ι) (q : Plaq4 L (2 * M) → ι) :
    changeCount o (symUp hM o q) + changeCount o (symUp hM o (reflPattern hM q)) + 2 * crossCount hM o q =
      2 * changeCount o q := by
  let u (r : Plaq4 L (2 * M) → ι) : ℕ := ∑ a ∈ Finset.univ.filter isUp, if r a ≠ o then 1 else 0
  have hsym : ∀ r : Plaq4 L (2 * M) → ι, changeCount o (symUp hM o r) = 2 * u r := by
    intro r
    unfold changeCount
    rw [sum_plaq_split hM, sum_cross hM]
    have h1 : ∑ a ∈ Finset.univ.filter isUp, (if symUp hM o r a ≠ o then 1 else 0) = u r :=
      Finset.sum_congr rfl fun a ha => by rw [symUp_up hM o r (Finset.mem_filter.mp ha).2]
    have h2 : ∑ a ∈ Finset.univ.filter isUp,
        (if symUp hM o r (reflPlaq (by omega : 1 ≤ M) a) ≠ o then 1 else 0) = u r :=
      Finset.sum_congr rfl fun a ha => by rw [symUp_refl hM o r (Finset.mem_filter.mp ha).2]
    have h3 : ∑ j, (if symUp hM o r (crossPlaq hM j) ≠ o then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [symUp_cr hM o r (crossPlaq_isCr hM j)]; simp
    rw [h1, h2, h3]; ring
  have hall : changeCount o q = u q + u (reflPattern hM q) + crossCount hM o q := by
    unfold changeCount
    rw [sum_plaq_split hM, sum_cross hM]
    rfl
  rw [hsym, hsym, hall]; ring

lemma symUp_map {ι κ : Type*} (hM : 2 ≤ M) (V : ι → κ) (o : ι) (q : Plaq4 L (2 * M) → ι) :
    V ∘ symUp hM o q = symUp hM (V o) (V ∘ q) := by
  funext a
  simp only [Function.comp_apply, symUp]
  split_ifs <;> rfl

variable {K : ℕ} [NeZero (2 * K)]

lemma exists_cross_transport (hK : 2 ≤ K) (β : ℝ) (a : Plaq4 (2 * K) (2 * K)) :
    ∃ E : Plaq4 (2 * K) (2 * K) ≃ Plaq4 (2 * K) (2 * K),
      (∀ q, anglePartition β (q ∘ E) = anglePartition β q) ∧ isCr (E.symm a) := by
  obtain ⟨x, e⟩ := a
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin 4, μ ∈ e.1 := by
    induction e using planeIdx_cases with
    | _ μ ν h => exact ⟨μ, Sym2.mem_mk_left _ _⟩
  let perm : Equiv.Perm (Fin 4) := Equiv.swap μ 3
  let P := permPlaq4 (N := 2 * K) perm
  let t : ℕ := (permSite4 perm x).2.2.2.val
  have ht : t < 2 * K := (permSite4 perm x).2.2.2.isLt
  let S := shiftPlaq4 (L := 2 * K) (T := 2 * K) (K - 1 + 2 * K - t)
  have hP : ∀ q : Plaq4 (2 * K) (2 * K) → ℝ, anglePartition β (q ∘ P) = anglePartition β q :=
    anglePartition_transport β (piPermEquiv (permLink4 perm)) (measurePreserving_piHaar_perm _) P
      (plaqTrace_perm perm)
  have hS : ∀ q : Plaq4 (2 * K) (2 * K) → ℝ, anglePartition β (q ∘ S) = anglePartition β q :=
    anglePartition_transport β (piPermEquiv (timeShiftLink4 _)) (measurePreserving_piHaar_perm _) S
      (plaqTrace_shift _)
  refine ⟨(P.trans S).symm, fun q => ?_, ?_⟩
  · have h1 := hS (q ∘ (P.trans S).symm)
    have h2 := hP ((q ∘ (P.trans S).symm) ∘ S)
    have h3 : ((q ∘ (P.trans S).symm) ∘ S) ∘ P = q := by
      funext b
      change q ((P.trans S).symm ((P.trans S) b)) = q b
      rw [Equiv.symm_apply_apply]
    rw [h3] at h2
    exact (h2.trans h1).symm
  · rw [Equiv.symm_symm]
    refine ⟨?_, Or.inl ?_⟩
    · change (3 : Fin 4) ∈ Sym2.map perm e.1
      exact Sym2.mem_map.mpr ⟨μ, hμ, Equiv.swap_apply_left _ _⟩
    · change (t + (K - 1 + 2 * K - t)) % (2 * K) = K - 1
      rw [show t + (K - 1 + 2 * K - t) = K - 1 + 2 * K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem anglePartition_le (hK : 2 ≤ K) {β : ℝ} (hβ : 0 ≤ β) (α : Plaq4 (2 * K) (2 * K) → ℝ) :
    anglePartition β α ≤ wilsonPartition4 (2 * K) (2 * K) β := by
  classical
  let ι := Option (Plaq4 (2 * K) (2 * K))
  let V : ι → ℝ := fun i => i.elim 0 α
  let W : (Plaq4 (2 * K) (2 * K) → ι) → ℝ := fun q => anglePartition β (V ∘ q)
  have hWpos : ∀ q, 0 < W q := fun q => anglePartition_pos β _
  obtain ⟨m, hm⟩ := Finite.exists_max W
  let S : Finset (Plaq4 (2 * K) (2 * K) → ι) := Finset.univ.filter fun q => W q = W m
  have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image S (changeCount none) hS
  have hrW : W r = W m := (Finset.mem_filter.mp hr).2
  have hr1 : r = fun _ => none := by
    by_contra hne
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    obtain ⟨E, hE, hcr⟩ := exists_cross_transport hK β a
    let r' := r ∘ E
    have hr'W : W r' = W m := by rw [← hrW]; exact hE (V ∘ r)
    have hr'D : changeCount none r' = changeCount none r := changeCount_equiv _ r E
    obtain ⟨j, hj⟩ := exists_crossPlaq hK hcr
    have hcross : 1 ≤ crossCount hK none r' := by
      have h1 : r' (crossPlaq hK j) ≠ none := by
        rw [hj]
        change r (E (E.symm a)) ≠ none
        rwa [Equiv.apply_symm_apply]
      have h2 := Finset.single_le_sum (f := fun j => if r' (crossPlaq hK j) ≠ none then 1 else 0)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      refine le_trans ?_ h2
      simp [h1]
    have hsplit := changeCount_split hK none r'
    have hstep := angle_reflection_step hK hβ (V ∘ r')
    have e1 : symUp hK 0 (V ∘ r') = V ∘ symUp hK none r' := (symUp_map hK V none r').symm
    have e2 : symUp hK 0 (reflPattern hK (V ∘ r')) = V ∘ symUp hK none (reflPattern hK r') :=
      (symUp_map hK V none (reflPattern hK r')).symm
    rw [e1, e2] at hstep
    change W r' ^ 2 ≤ W (symUp hK none r') * W (symUp hK none (reflPattern hK r')) at hstep
    rw [hr'W, sq] at hstep
    have hpos := hWpos m
    have h1 := hm (symUp hK none r')
    have h2 := hm (symUp hK none (reflPattern hK r'))
    have hU : W (symUp hK none r') = W m := by
      refine le_antisymm h1 (le_of_mul_le_mul_right (hstep.trans ?_) hpos)
      exact mul_le_mul_of_nonneg_left h2 (hWpos _).le
    have hD : W (symUp hK none (reflPattern hK r')) = W m := by
      refine le_antisymm h2 (le_of_mul_le_mul_left (hstep.trans ?_) hpos)
      exact mul_le_mul_of_nonneg_right h1 (hWpos _).le
    have h3 := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
    have h4 := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)
    omega
  have hα : W (fun a => some a) = anglePartition β α := rfl
  rw [← hα]
  refine (hm _).trans_eq ?_
  rw [← hrW, hr1]
  exact anglePartition_zero β

end CouplingComparison

end YMMassGap.ScaleAnomaly
