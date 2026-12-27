module

public import SquareGap.Range.GaugeLeaves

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

namespace Results.YMSquareBound.Range.Activity
variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

variable {g : Gas E P} {W A X Q : Finset P} {p : P} {s : ℝ} {v : P → ℝ}

lemma moment_unique (g : Gas E P) (p : P) (X : Finset P) {F : Finset P → ℝ}
    (h : ∀ B ⊆ X, g.term (g.f p) B = ∑ Y ∈ B.powerset, F Y * g.term 1 (B \ Y)) :
    connected g p X = F X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [moment_sub, h X subset_rfl, ← add_sum_erase _ _ (mem_powerset_self X)]
    have z : g.term 1 (X \ X) = 1 := by simp [Gas.term, haar_one]
    rw [z, mul_one]
    have e : (∑ Y ∈ X.powerset.erase X, connected g p Y * g.term 1 (X \ Y)) =
        ∑ Y ∈ X.powerset.erase X, F Y * g.term 1 (X \ Y) := by
      refine sum_congr rfl fun Y hy => ?_
      obtain ⟨ne, hy⟩ := mem_erase.mp hy
      have s := mem_powerset.mp hy
      rw [ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩) (fun B hB => h B (hB.trans s))]
    rw [e, add_sub_cancel_right]

lemma separated {B : Finset P} (d : Disjoint A B) (nb : B.Nonempty)
    (root : ∀ C ⊆ A, ∀ D ⊆ B, g.term (g.f p) (C ∪ D) = g.term (g.f p) C * g.term 1 D)
    (rest : ∀ C ⊆ A, ∀ D ⊆ B, g.term 1 (C ∪ D) = g.term 1 C * g.term 1 D) :
    connected g p (A ∪ B) = 0 := by
  let F (Y : Finset P) := if Y ⊆ A then connected g p Y else 0
  have n : ¬A ∪ B ⊆ A := by
    obtain ⟨x,hx⟩ := nb
    exact fun h => disjoint_left.mp d (h (mem_union_right A hx)) hx
  suffices connected g p (A ∪ B) = F (A ∪ B) by simpa [F, n] using this
  refine moment_unique _ _ _ fun U hu => ?_
  let C := U ∩ A
  let D := U \ A
  have cu : C ⊆ U := inter_subset_left
  have ca : C ⊆ A := inter_subset_right
  have db : D ⊆ B := fun x hx => (mem_union.mp (hu (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have eq : U = C ∪ D := by
    ext x; unfold C D; rw [mem_union, mem_inter, Finset.mem_sdiff]; tauto
  have t : g.term (g.f p) U = g.term (g.f p) C * g.term 1 D := by
    exact (congrArg (g.term (g.f p)) eq).trans (root _ ca _ db)
  rw [t, moment, sum_mul]
  rw [← sum_subset (powerset_mono.mpr cu) (f := fun Y => F Y * g.term 1 (U \ Y))]
  · refine sum_congr rfl fun Y hy => ?_
    have se := (mem_powerset.mp hy).trans ca
    have e : U \ Y = (C \ Y) ∪ D := by
      ext x
      unfold C D
      rw [mem_union, Finset.mem_sdiff, Finset.mem_sdiff, mem_inter, Finset.mem_sdiff]
      have s : x ∈ Y → x ∈ A := fun m => se m
      tauto
    unfold F
    rw [ite_eq_left se, e, rest _ (sdiff_subset.trans ca) _ db, mul_assoc]
  · intro Y hy hn
    have ne : ¬Y ⊆ A := fun h => hn (mem_powerset.mpr (subset_inter (mem_powerset.mp hy) h))
    simp [F,ne]

theorem forest_zero : ForestZero := by
  intro L T _ _ hL hT b p A B pa pb d nb h
  refine separated d nb ?_ ?_
  · intro C ca D db
    have pc : p ∉ C := fun k => pa (ca k)
    have pd : p ∉ D := fun k => pb (db k)
    have pn : p ∉ C ∪ D := fun k => (mem_union.mp k).elim pc pd
    have hd : Disjoint (insert p C) D := disjoint_insert_left.mpr ⟨pd, d.mono ca db⟩
    rw [term_root b pn, term_root b pc, term_one, ← insert_union]
    exact weight_split hL hT b hd (h.subset
      (inter_subset_inter (support_mono (insert_subset_insert _ ca)) (support_mono db)))
  · intro C ca D db
    rw [term_one, term_one, term_one]
    exact weight_split hL hT b (d.mono ca db)
      (h.subset (inter_subset_inter (support_mono (ca.trans (subset_insert _ _))) (support_mono db)))

end Results.YMSquareBound.Range.Activity
