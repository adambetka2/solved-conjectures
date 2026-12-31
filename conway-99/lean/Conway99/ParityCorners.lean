module

public import Conway99.ParityCycles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

variable {c : V → ZMod 2}

namespace Root

variable {full : Bool} (r : Root G x full)

lemma mismatch_vanish (h : TriangleParity G c) (ij : i ≠ j) (q : ∀ s, r.bond i j s) :
    r.mismatch c (i,j) = 0 := by
  have b (s : Bool) : c (r.point i j s true) + c (r.point i j s false) = c (r.pt i s) :=
    h (r.sides ij s true).2.1.symm (r.sides ij s false).2.1.symm (q s)
  have f : Function.Injective (fun t : Bool × Bool => r.point i j t.1 t.2) := by
    rintro ⟨s,t⟩ ⟨e,g⟩ a
    exact Prod.ext (r.point_inj ij a).1 (r.point_inj ij a).2
  simp only [mismatch,cell,sum_image f.injOn,Fintype.sum_prod_type,Fintype.sum_bool,b]
  rw [h (r.touch i true) (r.touch i false) (r.flip i true),parity_pair]

lemma uncovered_point (h : TriangleParity G c) (p : (i,j) ∈ r.faults c) :
    ∃ y ∈ r.cell i j, y ∈ exceptional G x := by
  have ij : i ≠ j := (ordered.mp (mem_filter.mp p).1).ne
  have a : ¬ ∀ s, r.bond i j s := fun b => (mem_filter.mp p).2 (r.mismatch_vanish h ij b)
  have u := (mem_filter.mp p).2
  rw [r.mismatch_symm] at u
  have b : ¬ ∀ t, r.bond j i t := fun d => u (r.mismatch_vanish h ij.symm d)
  obtain ⟨s,u⟩ := not_forall.mp a
  obtain ⟨t,v⟩ := not_forall.mp b
  exact ⟨_,r.belongs i j s t,(r.point_pos ij s t).mpr ⟨u,v⟩⟩

lemma another_corner (ij : i ≠ j) (m : y ∈ r.cell i j) (u : y ∈ exceptional G x) :
    ∃ z ∈ r.cell i j, z ≠ y ∧ (z ∈ exceptional G x ∨ z ∈ excess G x) := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp m
  have q := (r.point_pos ij s t).mp u
  by_cases a : r.bond i j (!s)
  · by_cases b : r.bond j i (!t)
    · refine ⟨_,r.belongs i j (!s) (!t),?_,Or.inr ((r.point_neg ij _ _).mpr ?_)⟩
      · exact fun e => (Bool.not_eq_self s).mp (r.point_inj ij e).1
      · simpa only [Bool.not_not] using And.intro a (And.intro b q)
    exact ⟨_,r.belongs i j s (!t),fun e => (Bool.not_eq_self t).mp (r.point_inj ij e).2,
      Or.inl ((r.point_pos ij s (!t)).mpr ⟨q.1,b⟩)⟩
  exact ⟨_,r.belongs i j (!s) t,fun e => (Bool.not_eq_self s).mp (r.point_inj ij e).1,
    Or.inl ((r.point_pos ij (!s) t).mpr ⟨a,q.2⟩)⟩

def toll (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (if y ∈ exceptional G x then 1 else 0) + (if y ∈ excess G x then 1 else (0:ℕ))

lemma toll_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ y ∈ across G x, toll G x y = (exceptional G x).card + (excess G x).card := by
  have a : (across G x).filter (· ∈ exceptional G x) = exceptional G x := by
    ext y
    simp [exceptional]
  have b : (across G x).filter (· ∈ excess G x) = excess G x := by
    ext y
    simp [excess]
  simp only [toll,sum_add_distrib,← sum_filter,a,b,sum_const,smul_eq_mul,mul_one]

lemma mismatch_cost (h : TriangleParity G c) (p : (i,j) ∈ r.faults c) :
    2 ≤ ∑ y ∈ r.cell i j, toll G x y := by
  obtain ⟨y,m,u⟩ := r.uncovered_point h p
  have d : i ≠ j := (ordered.mp (mem_filter.mp p).1).ne
  obtain ⟨z,n,b,w⟩ := r.another_corner d m u
  have l : ({z,y} : Finset V) ⊆ r.cell i j :=
    insert_subset n (singleton_subset_iff.mpr m)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := toll G x) l (by intros; omega))
  rw [sum_pair b]
  simp only [toll,u,ite_true]
  rcases w with t | t <;> simp only [t,ite_true] <;> omega

include r in
theorem parity_corners (h : TriangleParity G c) (t : c x ≠ 0) :
    6 ≤ (exceptional G x).card + (excess G x).card := by
  have q := sum_le_sum (s := r.faults c) (f := fun _ => 2)
    (g := fun p => ∑ y ∈ r.cell p.1 p.2, toll G x y) (fun _ m => r.mismatch_cost h m)
  have z := q.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  rw [← r.sum_tiles,toll_sum,sum_const,smul_eq_mul] at z
  have := r.three_faults h t
  omega

end Root

end Conway99.Cells
