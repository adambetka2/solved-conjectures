module

public import SquareGap.Range.RootExpansion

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

lemma sum_unique {f h : Finset P → ℝ} (A : Finset P)
    (e : ∀ B ⊆ A, ∑ X ∈ B.powerset, f X = ∑ X ∈ B.powerset, h X) :
    f A = h A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have eq := e A subset_rfl
    have r : ∑ X ∈ A.powerset.erase A, f X = ∑ X ∈ A.powerset.erase A, h X := by
      refine sum_congr rfl fun X hx => ?_
      obtain ⟨ne, hx⟩ := mem_erase.mp hx
      exact ih X (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hx, ne⟩)
        (fun B hB => e B (hB.trans (mem_powerset.mp hx)))
    rw [← add_sum_erase _ f (mem_powerset_self A), ← add_sum_erase _ h (mem_powerset_self A), r] at eq
    exact add_right_cancel eq

lemma sums (A : Finset P) (F : Finset P → Finset P → ℝ) :
    (∑ X ∈ A.powerset, ∑ Y ∈ X.powerset, F Y (X \ Y)) =
      ∑ Y ∈ A.powerset, ∑ B ∈ (A \ Y).powerset, F Y B := by
  let I := fun Y : Finset P => A.powerset.filter fun X => Y ⊆ X
  have he (X Y : Finset P) :
      X ∈ A.powerset ∧ Y ∈ X.powerset ↔ X ∈ I Y ∧ Y ∈ A.powerset := by
    simp only [I, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h, h.2.trans h.1⟩, And.left⟩
  rw [sum_comm' he]
  refine sum_congr rfl fun Y hy => ?_
  refine sum_nbij' (fun X => X \ Y) (fun B => Y ∪ B) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro X hX
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hX).1) subset_rfl)
  · intro B hB
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hy)
      ((mem_powerset.mp hB).trans sdiff_subset)), subset_union_left⟩
  · intro X hX
    exact union_sdiff_of_subset (mem_filter.mp hX).2
  · intro B hB
    ext x
    rw [Finset.mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, (mem_sdiff.mp (mem_powerset.mp hB h)).2⟩⟩

theorem moment (g : Gas E P) (p : P) (A : Finset P) :
    g.term (g.f p) A = ∑ Y ∈ A.powerset, connected g p Y * g.term 1 (A \ Y) := by
  refine sum_unique (h := fun X => ∑ Y ∈ X.powerset, connected g p Y * g.term 1 (X \ Y)) A ?_
  intro B _
  rw [← g.haar_all, expansion, sums B (fun Y C => connected g p Y * g.term 1 C)]
  exact sum_congr rfl fun Y _ => by rw [g.Z_eq, mul_sum]

lemma moment_sub (g : Gas E P) (p : P) (A : Finset P) :
    connected g p A = g.term (g.f p) A -
      ∑ Y ∈ A.powerset.erase A, connected g p Y * g.term 1 (A \ Y) := by
  have z : g.term 1 (A \ A) = 1 := by simp [Gas.term, haar_one]
  rw [moment, ← add_sum_erase _ _ (mem_powerset_self A), z, mul_one, add_sub_cancel_right]

open Sheet

variable {L T : ℕ} [NeZero L] [NeZero T]
variable {p : Plaq L T} {X : Finset (Plaq L T)}

lemma term_one (b : ℝ) (X : Finset (Plaq L T)) :
    (plaquettes L T b).term 1 X = weight b X := by rw [Gas.term, one_mul]; rfl

lemma term_root (b : ℝ) (hn : p ∉ X) :
    (plaquettes L T b).term ((plaquettes L T b).f p) X = weight b (insert p X) := by
  rw [weight, prod_insert hn]
  rfl

theorem single_zero : SingleZero := by
  intro L T _ _ hL hT b p X pn hx h
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [moment_sub, term_root b pn, boundary_zero hL hT hx h]
    rw [zero_sub, neg_eq_zero]
    obtain ⟨e, q, hq, he, hr⟩ := h
    refine sum_eq_zero fun Y hy => ?_
    have se := mem_powerset.mp (mem_erase.mp hy).2
    have ss := Finset.ssubset_iff_subset_ne.mpr ⟨se, (mem_erase.mp hy).1⟩
    have sub := insert_subset_insert p se
    by_cases h : q ∈ insert p Y
    · have a : Single (insert p Y) e := ⟨q,h,he,fun r h' => hr r (sub h')⟩
      rw [ih Y ss (fun hp => pn (se hp)) (sub.trans hx) ⟨e,a⟩, zero_mul]
    · have hq' := mem_insert.mp hq
      have qy : q ∈ X \ Y := mem_sdiff.mpr ⟨hq'.resolve_left (fun eq => h (by simp [eq])),
        fun a => h (mem_insert_of_mem a)⟩
      have sub' : X \ Y ⊆ insert p X := sdiff_subset.trans (subset_insert _ _)
      have a : Single (X \ Y) e := ⟨q,qy,he,fun r h' => hr r (sub' h')⟩
      rw [term_one, boundary_zero hL hT (sub'.trans hx) ⟨e,a⟩, mul_zero]

theorem tree_value : TreeValue := by
  intro L T _ _ hL hT b p X pn hx h
  rw [moment_sub, term_root b pn]
  refine sub_eq_self.mpr (sum_eq_zero fun Y hy => ?_)
  have se := mem_powerset.mp (mem_erase.mp hy).2
  have sub := insert_subset_insert p se
  have ne : insert p Y ≠ insert p X := by
    intro eq
    have e := congrArg (fun Z : Finset (Plaq L T) => Z.erase p) eq
    simp only [erase_insert pn, erase_insert (show p ∉ Y from fun hp => pn (se hp))] at e
    exact (mem_erase.mp hy).1 e
  obtain ⟨e, he, _⟩ := h _ sub (insert_nonempty _ _) ne
  rw [single_zero hL hT b p Y (fun hp => pn (se hp)) (sub.trans hx) ⟨e, he⟩, zero_mul]

theorem tree_bound (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (pn : p ∉ X)
    (hx : insert p X ⊆ plaqs L T) (hn : X.Nonempty) (h : Sheet.Connected (insert p X)) :
    |connected (plaquettes L T b) p X| ≤ power b (X.card + 1) := by
  rw [tree_value hL hT b p X pn hx h, ← card_insert_of_notMem pn]
  exact surface_estimate hL hT hb hx (by
    rw [card_insert_of_notMem pn]
    have := card_pos.mpr hn
    omega) h

end Results.YMSquareBound.Range.Activity
