module

public import Conway99.FourthRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "N" => G.neighborFinset

def linkSites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y i : V) : Finset V :=
  (G.neighborFinset x).filter (fun j => i ≠ j ∧ G.Adj x i ∧
    ∃ z ∈ advances G x y, G.Adj i z ∧ G.Adj j z)

def linkMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Matrix V V ℚ :=
  Matrix.of fun i j => if j ∈ linkSites G x y i then 1 else 0

local notation "Λ" => linkMatrix G
local notation "S" => linkSites G

lemma link_apply (x y i j : V) : Λ x y i j = if j ∈ S x y i then 1 else 0 := rfl

lemma mem_linkSites (h : G.IsSRGWith 99 14 1 2) :
    j ∈ S x y i ↔ ∃ z, circuit G x i z j ∧ G.Adj y z := by
  constructor
  · intro l
    obtain ⟨p,n,a,z,m,b,c⟩ := mem_filter.mp l
    obtain ⟨f,t⟩ := mem_advances.mp m
    exact ⟨z,⟨(mem_across.mp t).1,n,a,b,c.symm,
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p).symm⟩,f⟩
  rintro ⟨z,q,f⟩
  exact mem_filter.mpr ⟨by simpa using q.2.2.2.2.2.symm,q.2.1,q.2.2.1,z,
    mem_advances.mpr ⟨f,mem_across.mpr ⟨q.1,q.missing h⟩⟩,q.2.2.2.1,q.2.2.2.2.1.symm⟩

lemma link_swap (m : j ∈ S x y i) : i ∈ S x y j := by
  obtain ⟨b,n,a,z,t,p,q⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨by simpa using a,n.symm,by simpa using b,z,t,q,p⟩

lemma link_first (m : j ∈ S x y i) : G.Adj x i := (mem_filter.mp m).2.2.1

lemma link_last (m : j ∈ S x y i) : G.Adj x j := link_first (link_swap m)

lemma link_ne (m : j ∈ S x y i) : i ≠ j := (mem_filter.mp m).2.1

lemma link_across (h : G.IsSRGWith 99 14 1 2) (m : j ∈ S x y i) :
    j ∈ across G i := by
  obtain ⟨z,q,_⟩ := (mem_linkSites h).mp m
  exact mem_across.mpr ⟨q.2.1,q.rot.missing h⟩

lemma link_empty (f : ¬G.Adj x i) (y : V) : S x y i = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ m => f (link_first m)

lemma link_symm (x y : V) : (Λ x y).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,link_apply,link_apply]
  exact if_congr ⟨link_swap,link_swap⟩ rfl rfl

lemma link_corner (h : G.IsSRGWith 99 14 1 2) (q : circuit G i a j b) :
    j ∈ S x y i ↔ (x = a ∧ G.Adj b y) ∨ (x = b ∧ G.Adj a y) := by
  rw [mem_linkSites h]
  constructor
  · rintro ⟨z,c,f⟩
    rcases common_pair h q c.rot.rev with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,f.symm⟩
    · exact .inr ⟨rfl,f.symm⟩
  rintro (⟨rfl,f⟩|⟨rfl,f⟩)
  · exact ⟨_,q.rot.rev,f.symm⟩
  exact ⟨_,q.rev.rot.rev,f.symm⟩

lemma cross_single (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    crossEnd G (Matrix.single x y 1) = Λ x y := by
  ext i j
  rw [link_apply]
  by_cases t : j ∈ across G i
  · obtain ⟨a,b,q⟩ := circuit_of_across h t
    rw [cross_move h _ q]
    have s := mem_across.mpr ⟨q.2.1,q.rot.missing h⟩
    by_cases f : x = a
    · subst x
      rw [keep_single s m,keep_single_off q.2.1,add_zero]
      exact if_congr (by simp [link_corner h q,q.2.1]) rfl rfl
    by_cases g : x = b
    · subst x
      rw [keep_single_off f,keep_single (Diagonal.reverse s) m,zero_add]
      exact if_congr (by simp [link_corner h q,f]) rfl rfl
    rw [keep_single_off f,keep_single_off g,zero_add,ite_eq_right]
    simp [link_corner h q,f,g]
  rw [cross_out _ t,ite_eq_right (fun k => t (link_across h k))]

lemma reflection_cross (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    reflection G X = crossEnd G X - X := by
  ext i j
  by_cases t : j ∈ across G i
  · obtain ⟨a,b,q⟩ := circuit_of_across h t
    have m := mem_across.mpr ⟨q.2.1,q.rot.missing h⟩
    rw [reflection_apply,Matrix.sub_apply,Matrix.smul_apply,contact_apply,(sign_proj h).map_id _ p,
      sign_circuit h _ q, (shift_symm (G := G) p.symm).apply i j,
      (shift_symm (G := G) p.symm).apply a b,Matrix.sub_apply,cross_move h _ q,
      keep_edge_sum p m,keep_edge_sum p (Diagonal.reverse m),shift_apply,Matrix.add_apply,
      Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.symm b a,p.square q,smul_eq_mul]
    ring
  have t₁ : shift G X i j = 0 := by
    by_cases n : i = j
    · subst j; exact p.shift_diag _
    exact p.shift_edge h (by_contra fun a => t (mem_across.mpr ⟨n,a⟩))
  rw [reflection_apply, Matrix.sub_apply,t₁,Matrix.smul_apply,(contact_signs h X).out t,
    Matrix.sub_apply,cross_out _ t,p.out t,smul_zero]

lemma reflection_links (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    reflection G (impulse x y u v) =
      Λ x y + Λ y x - Λ u v - Λ v u - impulse x y u v := by
  have t := mem_across.mpr ⟨q.1,q.missing h⟩
  have e := mem_across.mpr ⟨q.2.1,q.rot.missing h⟩
  rw [reflection_cross h (impulse_signs h q),impulse,map_sub,map_sub,map_add,
    cross_single h t,cross_single h (Diagonal.reverse t),cross_single h e,
    cross_single h (Diagonal.reverse e)]

end Conway99.Correspondence
