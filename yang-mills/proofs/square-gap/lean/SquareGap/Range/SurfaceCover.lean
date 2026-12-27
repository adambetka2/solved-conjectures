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
variable {I : Type*} [DecidableEq I]

def Cover (H : Finset (Finset I)) (q : ℝ) : Prop :=
  ∀ A : Finset I, A.Nonempty → (∃ X ∈ H, A ⊆ X ∧ A ≠ X) →
    ∃ B : Finset (Finset I), (∀ Y ∈ B, Y.Nonempty ∧ Disjoint A Y) ∧
      (∑ Y ∈ B, q ^ Y.card) ≤ 1 ∧ ∀ X ∈ H, A ⊆ X → ∃ Y ∈ B, Y ⊆ X

theorem cover_sum {H : Finset (Finset I)} {q : ℝ} (hq : 0 ≤ q) (hc : Cover H q)
    (n : ℕ) {A : Finset I} (ha : A.Nonempty)
    (hn : ∀ X ∈ H, A ⊆ X → X.card ≤ n + A.card) :
    (∑ X ∈ H with A ⊆ X, q ^ (X.card - A.card)) ≤ 1 := by
  induction n generalizing A with
  | zero =>
    have hh : H.filter (A ⊆ ·) ⊆ {A} := by
      intro X hx
      obtain ⟨hx,hax⟩ := mem_filter.mp hx
      exact mem_singleton.mpr (eq_of_subset_of_card_le hax (by simpa using hn X hx hax)).symm
    exact (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => pow_nonneg hq _)).trans (by simp)
  | succ n ih =>
    by_cases he : ∃ X ∈ H, A ⊆ X ∧ A ≠ X
    · obtain ⟨B,hb,hs,hcover⟩ := hc A ha he
      calc
        _ ≤ ∑ Y ∈ B, ∑ X ∈ H with A ∪ Y ⊆ X, q ^ (X.card - A.card) := by
          simp_rw [sum_filter]
          rw [Finset.sum_comm (s := B)]
          refine sum_le_sum fun X hx => ?_
          split_ifs with hax
          · obtain ⟨Y,hy,hyx⟩ := hcover X hx hax
            have hh := single_le_sum (s := B)
              (f := fun Y => if A ∪ Y ⊆ X then q ^ (X.card - A.card) else 0)
              (fun _ _ => ite_nonneg (pow_nonneg hq _) le_rfl) hy
            rwa [ite_eq_left (union_subset hax hyx)] at hh
          exact sum_nonneg fun _ _ => ite_nonneg (pow_nonneg hq _) le_rfl
        _ ≤ ∑ Y ∈ B, q ^ Y.card := by
          refine sum_le_sum fun Y hy => ?_
          have hcY := card_union_of_disjoint (hb Y hy).2
          have hp := card_pos.mpr (hb Y hy).1
          have hh := ih (A := A ∪ Y) (ha.mono subset_union_left) (by
            intro X hx hxy
            have h := hn X hx (subset_union_left.trans hxy)
            omega)
          apply le_trans _ (mul_le_of_le_one_right (pow_nonneg hq Y.card) hh)
          rw [mul_sum]
          refine sum_le_sum fun X hx => le_of_eq ?_
          have hu := card_le_card (mem_filter.mp hx).2
          rw [← pow_add]
          congr 1
          omega
        _ ≤ 1 := hs
    have hh : H.filter (A ⊆ ·) ⊆ {A} := by
      intro X hx
      obtain ⟨hx,hax⟩ := mem_filter.mp hx
      exact mem_singleton.mpr (by_contra fun h => he ⟨X,hx,hax,Ne.symm h⟩)
    exact (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => pow_nonneg hq _)).trans (by simp)

theorem cover_root {H : Finset (Finset I)} {q : ℝ} (hq : 0 ≤ q) (hc : Cover H q)
    (p : I) (hp : ∀ X ∈ H, p ∈ X) :
    (∑ X ∈ H, q ^ (X.card - 1)) ≤ 1 := by
  have h := cover_sum hq hc (H.biUnion id).card (singleton_nonempty p) (by
    intro X hx _
    exact (card_le_card (subset_biUnion_of_mem id hx)).trans (Nat.le_add_right _ _))
  rwa [filter_true_of_mem (fun X h => singleton_subset_iff.mpr (hp X h)), card_singleton] at h

variable {L T : ℕ} [NeZero L] [NeZero T]

theorem supported_cover (p : Plaq L T) : Cover (supportedSheets p) (1 / 5) := by
  classical
  rintro A ha ⟨X,hx,hax,hne⟩
  obtain ⟨hx0,_,hc,_⟩ := mem_filter.mp hx
  obtain ⟨e,⟨a,ha,hea,hu⟩,_⟩ := hc A hax ha hne
  let S := (plaqs L T).filter (fun q => e ∈ edges q)
  have has : a ∈ S := mem_filter.mpr ⟨mem_powerset.mp hx0 (hax ha),hea⟩
  have hh : (S \ A).card ≤ 5 := by
    have hs : S \ A ⊆ S.erase a := fun x hx =>
      mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hx).2 ha, (mem_sdiff.mp hx).1⟩
    exact (card_le_card hs).trans (by
      rw [card_erase_of_mem has]
      exact Nat.sub_le_sub_right (card_through_le e) 1)
  refine ⟨(S \ A).image (fun q => {q}),?_,?_,?_⟩
  · intro Y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨singleton_nonempty _, disjoint_singleton_right.mpr (mem_sdiff.mp hq).2⟩
  · rw [sum_image (by intro a _ b _ heq; simpa using heq)]
    simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul]
    have hn : ((S \ A).card : ℝ) ≤ 5 := by exact_mod_cast hh
    linarith
  intro Z hz haz
  obtain ⟨hz0,_,_,hl⟩ := mem_filter.mp hz
  by_contra h
  apply hl e
  refine ⟨a,haz ha,hea,fun q hq heq => ?_⟩
  by_cases hqa : q ∈ A
  · exact hu q hqa heq
  have hqs : q ∈ S := mem_filter.mpr ⟨mem_powerset.mp hz0 hq,heq⟩
  exact False.elim (h ⟨{q},mem_image_of_mem _ (mem_sdiff.mpr ⟨hqs,hqa⟩),singleton_subset_iff.mpr hq⟩)

theorem supported_count : SupportedCount := by
  classical
  intro L T _ _ _ _ p _
  exact cover_root (by norm_num) (supported_cover p) p (fun _ hx => (mem_filter.mp hx).2.1)

end Results.YMSquareBound.Range.Count
