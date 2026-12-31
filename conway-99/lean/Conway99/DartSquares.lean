module

public import Conway99.TraceMultiplicity
public import Conway99.OddWalks
public import Conway99.CornerSpace
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {z : V}

def parallel (G : _root_.SimpleGraph V) : _root_.SimpleGraph G.Dart :=
  (oppositeGraph G).comap _root_.SimpleGraph.Dart.toProd

instance parallelDec (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (parallel G).Adj := fun a b => circuitDec G a.fst a.snd b.snd b.fst

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma square_iff : (parallel G).Adj a b ↔ circuit G a.fst a.snd b.snd b.fst := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma parallel_symm (e : (parallel G).Adj a b) : (parallel G).Adj a.symm b.symm :=
  (square_iff.mp e).rot.rev

lemma parallel_inj (h : G.IsSRGWith 99 14 1 2)
    (e : (parallel G).Adj a b) (f : (parallel G).Adj a d) (p : b.fst = d.fst) : b = d := by
  have t : d.snd ∈ Diagonal.common G a.snd b.fst := by
    rw [p]
    exact Diagonal.mem_common.mpr ⟨(square_iff.mp f).2.2.2.1,d.adj⟩
  rw [(square_iff.mp e).rot.parents h, mem_insert, mem_singleton] at t
  exact _root_.SimpleGraph.Dart.ext _ _ (Prod.ext p (t.resolve_right (square_iff.mp f).1.symm).symm)

lemma parallel_mem (h : G.IsSRGWith 99 14 1 2)
    (e : (parallel G).Adj a b) (j : G.Adj a.snd z) :
    b.fst ∈ exterior G a.fst a.snd z := by
  have t := square_iff.mp e
  simp only [exterior, mem_erase, _root_.SimpleGraph.mem_neighborFinset]
  exact ⟨fun p => t.rot.missing h (p.symm ▸ j), t.2.1.symm, t.2.2.2.2.2.symm⟩

lemma parallel_onto (h : G.IsSRGWith 99 14 1 2) (i : G.Adj a.fst z) (j : G.Adj a.snd z)
    (x : V) (m : x ∈ exterior G a.fst a.snd z) :
    ∃ b, ∃ _ : b ∈ (parallel G).neighborFinset a, b.fst = x := by
  obtain ⟨y,⟨my,xy⟩,_⟩ := other_corner h a.adj i j m
  simp only [exterior, mem_erase, _root_.SimpleGraph.mem_neighborFinset] at m my
  exact ⟨⟨(x,y),xy⟩, (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
    (square_iff.mpr ⟨my.2.1.symm, m.2.1.symm, a.adj, my.2.2, xy.symm, m.2.2.symm⟩),rfl⟩

lemma parallel_sum {M : Type*} [AddCommMonoid M] (h : G.IsSRGWith 99 14 1 2)
    (i : G.Adj a.fst z) (j : G.Adj a.snd z) (g : V → M) :
    (∑ b ∈ (parallel G).neighborFinset a, g b.fst) = ∑ x ∈ exterior G a.fst a.snd z, g x := by
  refine sum_bij (fun b _ => b.fst) ?_ ?_ (parallel_onto h i j) (fun _ _ => rfl)
  · exact fun _ m => parallel_mem h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m) j
  · exact fun _ m _ n => parallel_inj h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)

lemma parallel_sum_snd {M : Type*} [AddCommMonoid M] (h : G.IsSRGWith 99 14 1 2)
    (i : G.Adj a.fst z) (j : G.Adj a.snd z) (g : V → M) :
    (∑ b ∈ (parallel G).neighborFinset a, g b.snd) = ∑ x ∈ exterior G a.snd a.fst z, g x := by
  refine Eq.trans ?_ (parallel_sum (a := a.symm) h j i g)
  refine sum_nbij' (fun b => b.symm) (fun b => b.symm) ?_ ?_
    (fun b _ => b.symm_symm) (fun b _ => b.symm_symm) (fun _ _ => rfl)
  · exact fun _ m => (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
      (parallel_symm ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
  · exact fun _ m => (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
      (parallel_symm (a := a.symm) ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))

lemma parallel_degree (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (parallel G).degree a = 12 := by
  obtain ⟨z,i,j⟩ := Diagonal.triangle h a.adj
  have m : a.snd ∈ G.neighborFinset a.fst := by simp
  have n : z ∈ (G.neighborFinset a.fst).erase a.snd := mem_erase.mpr ⟨j.ne.symm, by simpa using i⟩
  have e := parallel_sum (a := a) h i j (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, exterior, card_erase_of_mem n, card_erase_of_mem m,
    _root_.SimpleGraph.card_neighborFinset_eq_degree] at e
  rw [h.regular] at e
  exact e

lemma parallel_common (h : G.IsSRGWith 99 14 1 2) (n : a ≠ b) :
    #(Diagonal.common (parallel G) a b) ≤ 2 := by
  by_cases q : a.fst = b.fst
  · have t : Diagonal.common (parallel G) a b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d m
      obtain ⟨i,j⟩ := Diagonal.mem_common.mp m
      exact n (parallel_inj h i.symm j.symm q)
    simp [t]
  have e : #(Diagonal.common G a.fst b.fst) ≤ 2 := by
    rw [Diagonal.card_common]
    by_cases p : G.Adj a.fst b.fst
    · rw [h.of_adj _ _ p]; norm_num
    · rw [h.of_not_adj q p]
  refine le_trans (card_le_card_of_injOn (fun d => d.fst) ?_ ?_) e
  · intro d m
    obtain ⟨i,j⟩ := Diagonal.mem_common.mp m
    exact Diagonal.mem_common.mpr
      ⟨(square_iff.mp i).2.2.2.2.2.symm,(square_iff.mp j).2.2.2.2.2.symm⟩
  · intro d m f k
    exact parallel_inj h (Diagonal.mem_common.mp m).1 (Diagonal.mem_common.mp k).1

def twoSteps (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℚ :=
  (parallel G).adjMatrix ℚ * (parallel G).adjMatrix ℚ - (12 : ℚ) • 1

lemma steps_entries (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    0 ≤ twoSteps G a b ∧ twoSteps G a b ≤ 2 := by
  by_cases n : a = b
  · subst b
    rw [twoSteps, Matrix.sub_apply, _root_.SimpleGraph.adjMatrix_mul_self_apply_self,
      parallel_degree h]
    norm_num
  have e : (twoSteps G) a b = #(Diagonal.common (parallel G) a b) := by
    rw [twoSteps, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right n, smul_zero,
      sub_zero, _root_.SimpleGraph.adjMatrix_mul_apply]
    simp only [_root_.SimpleGraph.adjMatrix_apply, sum_boole]
    congr 2
    ext d
    simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset, Diagonal.mem_common]
    exact and_congr_right fun _ => _root_.SimpleGraph.adj_comm _ _ _
  rw [e]
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast parallel_common h n⟩

lemma steps_sum (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ∑ b, twoSteps G a b = 132 := by
  have e : (parallel G).adjMatrix ℚ *ᵥ (1 : G.Dart → ℚ) = (12 : ℚ) • (1 : G.Dart → ℚ) := by
    funext d
    simp [_root_.SimpleGraph.adjMatrix_mulVec_apply, parallel_degree h]
  have f : twoSteps G *ᵥ (1 : G.Dart → ℚ) = (132 : ℚ) • (1 : G.Dart → ℚ) := by
    rw [twoSteps, sub_mulVec, ← mulVec_mulVec, e, mulVec_smul, e, smul_mulVec, one_mulVec]
    funext d
    norm_num
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    using congrFun f a

lemma steps_eigen (w : G.Dart → ℚ)
    (e : (parallel G).adjMatrix ℚ *ᵥ w = (-11 : ℚ) • w) :
    twoSteps G *ᵥ w = (109 : ℚ) • w := by
  rw [twoSteps, sub_mulVec, ← mulVec_mulVec, e, mulVec_smul, e, smul_mulVec, one_mulVec]
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

noncomputable def turn (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : G.Dart :=
  ⟨(a.snd, mate h a.fst a.snd), (mate_adj h a.adj).2⟩

lemma turn_twice (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (turn h (turn h a)).toProd = (mate h a.fst a.snd, a.fst) := by
  exact Prod.ext rfl (mate_eq h (mate_adj h a.adj).2 a.adj.symm (mate_adj h a.adj).1.symm)

lemma turn_thrice (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    turn h (turn h (turn h a)) = a := by
  apply _root_.SimpleGraph.Dart.ext
  change ((turn h (turn h a)).snd, mate h (turn h (turn h a)).fst (turn h (turn h a)).snd) = _
  rw [turn_twice]
  exact Prod.ext rfl (mate_eq h (mate_adj h a.adj).1.symm (mate_adj h a.adj).2.symm a.adj)

noncomputable def rotation (h : G.IsSRGWith 99 14 1 2) : Equiv.Perm G.Dart where
  toFun := turn h
  invFun a := turn h (turn h a)
  left_inv := turn_thrice h
  right_inv := turn_thrice h

omit [DecidableEq V] in
lemma dart_count (h : G.IsSRGWith 99 14 1 2) : Fintype.card G.Dart = 1386 := by
  rw [G.dart_card_eq_sum_degrees, sum_congr rfl (fun a _ => h.regular a),
    sum_const, card_univ, h.card]
  norm_num

end Conway99.Correspondence
