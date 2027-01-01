module

public import Conway99.DistantDefect

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
open Diagonal
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G
local notation "N" => G.neighborFinset
local notation "X₁" => advances G y x
local notation "X₂" => advances G x y
local notation "ω" => distantWeight G
local notation "R" => contactDefect G

lemma outer_link_bound (h : G.IsSRGWith 99 14 1 2)
    (w : G.Adj x a) (l : G.Adj a i) (r : G.Adj a j) (n : j ≠ x) (y : V) :
    (Λ x y * A) i j ≤ A x i := by
  by_cases e : G.Adj x i
  · have s : (S x y i).filter (fun k => G.Adj k j) ⊆ (common G x j).erase a := by
      intro k p
      obtain ⟨q,f⟩ := mem_filter.mp p
      have m : k ≠ a := fun g => (mem_across.mp (link_across h q)).2 (g.symm ▸ l.symm)
      exact mem_erase.mpr ⟨m,mem_common.mpr ⟨link_last q,f.symm⟩⟩
    have t := card_le_card s
    rw [card_erase_of_mem (mem_common.mpr ⟨w,r.symm⟩)] at t
    have v := common_two h n.symm
    rw [link_adj,show A x i = 1 by simp [e]]
    simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
    exact_mod_cast (show #((S x y i).filter (fun k => G.Adj k j)) ≤ 1 by omega)
  rw [link_adj_out e]
  exact (adj_zero_one G _ _).1

lemma outer_shift_bound (h : G.IsSRGWith 99 14 1 2) (t : circuit G a i b j)
    (w : G.Adj x a) (n : i ≠ x) (m : j ≠ x) (y : V) :
    L (Λ x y) i j ≤ A x i + A x j := by
  have g : Λ x y i j = 0 := by
    rw [link_apply,ite_eq_right]
    intro p
    exact t.2.1 (Diagonal.unique h w (link_first p) t.2.2.1 (link_last p) t.2.2.2.2.2.symm)
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (link_symm x y),g]
  linarith only [outer_link_bound h w t.2.2.1 t.2.2.2.2.2.symm m y,
    outer_link_bound h w t.2.2.2.2.2.symm t.2.2.1 n y]

lemma weight_through (h : G.IsSRGWith 99 14 1 2) (t : circuit G a i b j) :
    throughSum G x y a b = A x i + A x j + (A y i + A y j) := by
  rw [throughSum,through_count h t,through_count h t.rot.rot.rev]

lemma weight_opposite_sandwich (q : circuit G x u y v) (t : circuit G a i b j)
    (p : 0 < ω x y u v a b) : 0 ≤ (A * d * A) i j := by
  have n := weight_common q p t.2.2.1 t.2.2.2.1.symm
  have m := weight_common q p t.2.2.2.2.2.symm t.2.2.2.2.1
  have f := (weight_away p).2.2.1
  have e : A i u * A v j = 0 := by
    by_cases w : G.Adj i u
    · have k : ¬ G.Adj v j := fun y => f ⟨i,j,n.1,m.1,w.symm,y,t⟩
      simp [k]
    simp [w]
  have z : A i v * A u j = 0 := by
    by_cases w : G.Adj i v
    · have k : ¬ G.Adj u j := fun y => f ⟨j,i,m.1,n.1,y,w.symm,t.rev⟩
      simp [k]
    simp [w]
  rw [sandwich_impulse,e,z,sub_zero,sub_zero]
  exact add_nonneg (mul_nonneg (adj_zero_one G _ _).1 (adj_zero_one G _ _).1)
    (mul_nonneg (adj_zero_one G _ _).1 (adj_zero_one G _ _).1)

lemma weight_opposite (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (t : circuit G a i b j) (p : 0 < ω x y u v a b) :
    -throughSum G x y a b ≤ 2*R d i j := by
  have n := weight_common q p t.2.2.1 t.2.2.2.1.symm
  have m := weight_common q p t.2.2.2.2.2.symm t.2.2.2.2.1
  obtain ⟨l,r,_⟩ := weight_sites p
  have f := outer_shift_bound h t (mem_advances.mp l).1 n.1 m.1 y
  have g := outer_shift_bound h t.rot.rot.rev (mem_advances.mp r).1 n.2.1 m.2.1 x
  rw [weight_through h t]
  linarith only [f,g,weight_opposite_sandwich q t p,distant_defect_lower h q n m]

lemma through_small (h : G.IsSRGWith 99 14 1 2) (t : circuit G a i b j)
    (p : 0 < ω x y u v a b) :
    throughSum G x y a b = 0 ∨ throughSum G x y a b = 1 := by
  have w := (weight_away p).2.2.2.2
  have e : ∃ n : ℕ, throughSum G x y a b = n := by
    rw [weight_through h t]
    refine ⟨(if G.Adj x i then 1 else 0) + (if G.Adj x j then 1 else 0) +
      ((if G.Adj y i then 1 else 0) + (if G.Adj y j then 1 else 0)),?_⟩
    simp only [_root_.SimpleGraph.adjMatrix_apply,Nat.cast_add,apply_ite Nat.cast,
      Nat.cast_one,Nat.cast_zero]
  obtain ⟨n,f⟩ := e
  have z : n < 2 := by exact_mod_cast (show (n : ℚ) < 2 by rw [← f]; linarith)
  rcases (show n = 0 ∨ n = 1 by omega) with s|s <;> simp [f,s]

lemma distant_local (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (t : circuit G a i b j) (p : 0 < ω x y u v a b) :
    ω x y u v a b ≤ (R d a b + R d i j)^2 := by
  have f := weight_defect h q p
  have g := weight_opposite h q t p
  have w := (weight_sites p).2.2.le.trans (score_control x y u v a b)
  rcases through_small h t p with e|e
  · linarith only [sq_nonneg (R d a b + R d i j - 1),e,f,g,w]
  linarith only [sq_nonneg (R d a b + R d i j - 1/2),e,f,g,w]

end Conway99.Correspondence
