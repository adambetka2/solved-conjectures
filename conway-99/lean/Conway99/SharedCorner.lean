module

public import Conway99.FixedCorner

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => keepEnd G
local notation "B" => flipEnd G
local notation "C" => crossEnd G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma shared_corner_bound (h : G.IsSRGWith 99 14 1 2) (m : z ∈ across G x)
    (t : y ∈ across G x) (n : y ≠ z) (u₁ : G.Adj y u) (u₂ : G.Adj z u) (u₃ : G.Adj x u) :
    A (A (Matrix.single x y 1)) x z ≤ 1 := by
  rw [keep_two m t]
  have d : (common G y z).card ≤ 2 := by
    by_cases e : G.Adj y z
    · rw [Diagonal.one h e]; omega
    rw [two h (mem_across.mpr ⟨n,e⟩)]
  have l : common G y z ∩ across G x ⊆ (common G y z).erase u := by
    intro w p
    have q := mem_inter.mp p
    exact mem_erase.mpr ⟨fun e => (mem_across.mp q.2).2 (e.symm ▸ u₃),q.1⟩
  have r := card_le_card l
  rw [card_erase_of_mem (mem_common.mpr ⟨u₁,u₂⟩)] at r
  exact_mod_cast (show (common G y z ∩ across G x).card ≤ 1 by omega)

lemma keep_cross_zero (h : G.IsSRGWith 99 14 1 2) (m : z ∈ across G u)
    (n : ¬G.Adj x z) (y : V) :
    C (A (Matrix.single x y 1)) u z = 0 := by
  obtain ⟨a,b,q⟩ := circuit_of_across h m
  have f (i j : V) (e : G.Adj i z) : A (A (Matrix.single x y 1)) i j = 0 :=
    keep_row _ (keep_single_off (fun p : x = i => n (p.symm ▸ e)) y) j
  rw [cross_move h _ q,f _ _ q.2.2.2.1,f _ _ q.2.2.2.2.1.symm,add_zero]

lemma second_common (h : G.IsSRGWith 99 14 1 2) (m : z ∈ across G u)
    (t : x ∈ common G u z) : ∃ w, G.Adj u w ∧ G.Adj z w ∧ w ≠ x := by
  obtain ⟨a,b,n,c⟩ := card_eq_two.mp (two h m)
  rw [c,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · have s := mem_common.mp (show b ∈ common G u z by rw [c];simp)
    exact ⟨_,s.1,s.2,n.symm⟩
  have s := mem_common.mp (show a ∈ common G u z by rw [c];simp)
  exact ⟨_,s.1,s.2,n⟩

lemma keep_cross_bound (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    A (C (A (Matrix.single x y 1))) u v ≤ 1 := by
  obtain ⟨z,e,f⟩ := Diagonal.triangle h q.2.2.2.2.2.symm
  have t := forced_step h q.rot.rot.rev e f
  rw [keep_apply _ (mem_across.mpr ⟨q.2.1,q.rot.missing h⟩),sum_eq_single_of_mem z t.1]
  · have m := (mem_advances.mp t.1).2
    have d := mem_across.mp m
    obtain ⟨w,j,l,n⟩ := second_common h m (mem_common.mpr ⟨q.2.2.1.symm,e.symm⟩)
    have r : circuit G u x z w := ⟨d.1,n.symm,q.2.2.1.symm,e,l,j.symm⟩
    rw [cross_move h _ r,keep_row _ (keep_single_off n.symm y) x,add_zero]
    exact shared_corner_bound h (mem_across.mpr ⟨n.symm,r.rot.missing h⟩)
      (mem_across.mpr ⟨q.1,q.missing h⟩) (fun a => (mem_across.mp t.2).2 (a.symm ▸ l))
      q.2.2.2.1.symm j.symm q.2.2.1
  intro i s ne
  exact keep_cross_zero h (mem_advances.mp s).2
    (fun p => ne (Diagonal.unique h q.2.2.2.2.2.symm p (mem_advances.mp s).1 e f)) y

lemma cross_cross_keep (h : G.IsSRGWith 99 14 1 2) :
    tr (C ∘ₗ C ∘ₗ A) ≤ 16632 := by
  apply le_trans (trace_across_le (T := C ∘ₗ C ∘ₗ A) h 2 (fun X _ _ => cross_out _) ?_) (by norm_num)
  intro x y m
  obtain ⟨u,v,q⟩ := circuit_of_across h m
  rw [LinearMap.comp_apply, LinearMap.comp_apply,cross_move h _ q]
  linarith [keep_cross_bound h q,keep_cross_bound h q.rev]

end Conway99.Correspondence
