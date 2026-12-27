module

public import SquareGap.Range.TimeCover

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Cut
variable {L t : ℕ} [NeZero L] [NeZero t]

lemma full_log (L t : ℕ) [NeZero L] [NeZero t] (b : ℝ) :
    Real.log (wilsonPartitionRect L L L t b) =
      (plaqs L t).card * Real.log (Results.YMSurfaceGap.scale b) + logZ b (plaqs L t) := by
  have v (U : Config4 L t) : wilsonWeight4 b U =
      Results.YMSurfaceGap.scale b ^ (plaqs L t).card * (plaquettes L t b).all (plaqs L t) U := by
    have e := weight_eq b (w := fun _ => b) (A := plaqs L t) subset_rfl
      (fun _ _ => rfl) (fun _ h k => absurd h k) U
    rw [action_eq_weighted, ← wilsonAction4_eq_weighted] at e
    exact e
  rw [wilsonPartitionRect_eq_wilsonPartition4, wilsonPartition4]
  simp_rw [v]
  rw [integral_const_mul]
  change Real.log (Results.YMSurfaceGap.scale b ^ (plaqs L t).card *
    (plaquettes L t b).Z (plaqs L t)) = _
  rw [Real.log_mul (pow_pos (Results.YMSurfaceGap.scale_pos _) _).ne'
    ((plaquettes L t b).Z_pos (plaqs L t)).ne', Real.log_pow]
  rfl

lemma full_fold (t : ℕ) [NeZero t] (b : ℝ) :
    shortFold t b = 2 * logZ b (plaqs (2 * t) t) - logZ b (plaqs (2 * t) (2 * t)) := by
  have c := card_lift (A := plaqs (2 * t) t) subset_rfl
  rw [lift_full] at c
  rw [shortFold, full_log, full_log, c]
  push_cast
  ring

theorem fold_identity : FoldIdentity := by
  intro t _ ht b P Q
  let W := plaqs (2 * t) t
  have a : logZ b (lift W \ lift P) = 2 * logZ b (W \ P) := by
    rw [← lift_sdiff]
    exact logZ_lift (r := t) (by omega) le_rfl b sdiff_subset sdiff_disjoint
  have c : logZ b (lift W \ lift Q) = 2 * logZ b (W \ Q) := by
    rw [← lift_sdiff]
    exact logZ_lift (r := t / 2) (by omega) (by omega) b sdiff_subset sdiff_disjoint
  have e : logZ b ((lift W \ lift P) \ lift Q) = 2 * logZ b ((W \ P) \ Q) := by
    rw [← lift_sdiff, ← lift_sdiff]
    exact logZ_lift (r := t / 2) (by omega) (by omega) b
      (sdiff_subset.trans sdiff_subset) sdiff_disjoint
  have f : lift W = plaqs (2 * t) (2 * t) := lift_full _ _
  rw [full_fold, variation, variation]
  dsimp only
  rw [← f, e, a, c]
  unfold W
  ring

omit [NeZero L] [NeZero t] in
lemma card_seam (L t r : ℕ) (hr : 0 < r) (ht : r ≤ t) : (seam L t r).card = 3 * L ^ 3 := by
  let c := plaqPairs4.filter fun p => p.2 = 3
  have hc : c.card = 3 := by decide
  let i : Fin t := ⟨r - 1, by omega⟩
  let e : (Fin L × Fin L × Fin L) × (Fin 4 × Fin 4) ↪ Plaq L t :=
    ⟨fun p => ((p.1.1, p.1.2.1, p.1.2.2, i), p.2), by
      rintro ⟨⟨a,b,c⟩,p⟩ ⟨⟨d,f,g⟩,q⟩
      simp⟩
  have h : seam L t r = (univ ×ˢ c).map e := by
    ext p
    rcases p with ⟨⟨x,y,z,j⟩,p⟩
    rw [seam, Finset.mem_filter, plaqs, mem_product, Finset.mem_map]
    simp only [mem_univ, true_and, time, mem_product, c, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hj, he⟩
      have hj' : j = i := Fin.ext (by change j.val = r - 1; omega)
      exact ⟨((x,y,z),p), ⟨hp, he⟩, by subst j; rfl⟩
    · rintro ⟨⟨⟨a,b,f⟩,q⟩, ⟨hq,he⟩, h⟩
      simp [e] at h
      rcases h with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
      exact ⟨hq, show r - 1 + 1 = r by omega, he⟩
  rw [h, card_map, card_product, hc, card_univ]
  simp
  ring

omit [NeZero L] [NeZero t] in
lemma disjoint_seam (L t : ℕ) (ht : 3 ≤ t) : Disjoint (seam L t t) (seam L t (t / 2)) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h := (mem_filter.mp hp).2.1.symm.trans (mem_filter.mp hq).2.1
  omega

lemma variation_bound {b d : ℝ} {P Q : Finset (Plaq L t)} (hp : P ⊆ plaqs L t)
    (hd : Disjoint P Q) (h : Stable b P Q d) : |variation b P Q| ≤ P.card * d := by
  let W := plaqs L t
  let D := fun A => logZ b A - logZ b (A \ Q)
  have f (S : Finset (Plaq L t)) (hs : S ⊆ P) :
      |D ((W \ P) ∪ S) - D (W \ P)| ≤ S.card * d := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hn ih =>
      have ep : p ∈ P := hs (mem_insert_self _ _)
      have es : S ⊆ P := fun q hq => hs (mem_insert_of_mem hq)
      let A := (W \ P) ∪ S
      have ea : p ∉ A := by simp [A, ep, hn]
      have ne : p ∉ Q := disjoint_left.mp hd ep
      have sub : A ⊆ W := union_subset sdiff_subset (es.trans hp)
      have hc := h A sub subset_union_left p ep ea
      have ei : insert p A \ Q = insert p (A \ Q) := by
        ext q
        rw [Finset.mem_sdiff, mem_insert, mem_insert, Finset.mem_sdiff]
        by_cases e : q = p
        · subst q; simp [ne]
        · simp [e]
      have ee : D (insert p A) - D A = change b p A - change b p (A \ Q) := by
        unfold D change
        rw [ei]
        ring
      rw [union_insert, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ),
        add_mul, one_mul]
      exact (abs_sub_le (D (insert p A)) (D A) (D (W \ P))).trans
        (add_le_add (ee.symm ▸ hc) (ih es))
  have g : (W \ P) ∪ P = W := by
    ext q
    rw [mem_union, Finset.mem_sdiff]
    exact ⟨fun hq => hq.elim And.left (fun a => hp a), fun hq => (em (q ∈ P)).elim Or.inr fun hn => Or.inl ⟨hq, hn⟩⟩
  have s := f P subset_rfl
  rw [g] at s
  have eq : variation b P Q = D W - D (W \ P) := by unfold variation D W; dsimp; ring
  rwa [eq]

theorem seam_estimate : SeamEstimate := by
  intro t _ ht b d P Q h g
  have sp : P ⊆ plaqs (2 * t) t := filter_subset _ _
  have dis : Disjoint P Q := disjoint_seam _ _ ht
  have cp : P.card = 3 * (2 * t) ^ 3 := card_seam _ _ _ (by omega) le_rfl
  have h₁ := variation_bound sp dis h
  have h₂ := variation_bound (lift_sub _) (lift_disjoint dis) g
  rw [card_lift sp, cp] at h₂
  rw [cp] at h₁
  rw [fold_identity ht]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)) h₂).trans (le_of_eq ?_)
  push_cast
  ring

end Results.YMSquareBound.Range.Cut
