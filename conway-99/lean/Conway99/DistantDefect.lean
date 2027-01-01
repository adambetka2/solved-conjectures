module

public import Conway99.DistantWeight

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

def misses (x y u v i : V) : Prop := i ≠ x ∧ i ≠ y ∧ i ≠ u ∧ i ≠ v

lemma weight_ends (q : circuit G x u y v) (p : 0 < ω x y u v a b) :
    misses x y u v a ∧ misses x y u v b := by
  obtain ⟨l,r,_⟩ := weight_sites p
  have s := mem_advances.mp l
  have t := mem_advances.mp r
  have f := (mem_across.mp s.2)
  have g := (mem_across.mp t.2)
  exact ⟨⟨s.1.ne.symm,f.1.symm,fun k => f.2 (k.symm ▸ q.2.2.2.1.symm),
    fun k => f.2 (k.symm ▸ q.2.2.2.2.1)⟩,
    ⟨g.1.symm,t.1.ne.symm,fun k => g.2 (k.symm ▸ q.2.2.1),fun k => g.2 (k.symm ▸ q.2.2.2.2.2.symm)⟩⟩

lemma weight_common (q : circuit G x u y v) (p : 0 < ω x y u v a b)
    (s : G.Adj a i) (t : G.Adj b i) : misses x y u v i := by
  obtain ⟨l,r,_⟩ := weight_sites p
  have n (e : i ∈ common G x y) : False :=
    (weight_away p).2.1 ⟨mem_tips.mpr ⟨(mem_advances.mp l).1,i,e,s⟩,
      mem_tips.mpr ⟨(mem_advances.mp r).1,i,(common_symm G x y) ▸ e,t⟩⟩
  refine ⟨fun k => (mem_across.mp (mem_advances.mp r).2).2 (k ▸ t.symm),
    fun k => (mem_across.mp (mem_advances.mp l).2).2 (k ▸ s.symm),fun k => n ?_,fun k => n ?_⟩
  · rw [k]; exact mem_common.mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩
  rw [k]; exact mem_common.mpr ⟨q.2.2.2.2.2.symm,q.2.2.2.2.1⟩

omit [Fintype V] in
lemma impulse_off (s : misses x y u v a) (b : V) : d a b = 0 := by
  obtain ⟨e,f,g,k⟩ := s
  simp [impulse,e.symm,f.symm,g.symm,k.symm]

lemma shift_off (s : misses x y u v a) (t : misses x y u v b) : L d a b = 0 := by
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (impulse_symm _ _ _ _),
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  simp only [impulse_off s,impulse_off t,sum_const_zero,add_zero]

lemma defect_links (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (2 : ℚ) • R d = (24 : ℚ) • d + (2 : ℚ) • L d + (2 : ℚ) • (A * d * A) -
      L (Λ x y) - L (Λ y x) + L (Λ u v) + L (Λ v u) := by
  have e := congrArg (shift G) (reflection_links h q)
  rw [reflection_apply,map_sub,map_smul,square_shift h] at e
  simp only [map_sub,map_add] at e
  rw [contact_defect_apply,shift_apply G d]
  rw [shift_apply G d] at e
  linear_combination (norm := module) -e

lemma link_shift_positive (x y a b : V) : 0 ≤ L (Λ x y) a b := by
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (link_symm x y),link_apply]
  exact add_nonneg (add_nonneg (link_adj_pos (G := G) _ _ _ _) (link_adj_pos (G := G) _ _ _ _))
    (by split <;> norm_num)

lemma distant_defect_lower (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (s : misses x y u v a) (t : misses x y u v b) :
    2*(A * d * A) a b - L (Λ x y) a b - L (Λ y x) a b ≤ 2*R d a b := by
  have e := congrArg (fun M => M a b) (defect_links h q)
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,impulse_off s,
    shift_off s t] at e
  linarith only [e,link_shift_positive (G := G) u v a b,link_shift_positive (G := G) v u a b]

lemma weight_link_zero (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (p : 0 < ω x y u v a b) :
    L (Λ x y) a b = 0 ∧ L (Λ y x) a b = 0 := by
  obtain ⟨l,r,_⟩ := weight_sites p
  have n := (mem_across.mp (mem_advances.mp l).2).2
  have m := (mem_across.mp (mem_advances.mp r).2).2
  have g := weight_away p
  have f : (Λ x y * A) a b < 1 := by
    simpa only [awayStep,ite_eq_left g.1] using g.2.2.2.1
  have e : (Λ x y * A) a b = 0 := by
    by_contra v
    rw [link_adj] at f v
    obtain ⟨i,s,z⟩ := exists_ne_zero_of_sum_ne_zero v
    have d₁ : A i b = 1 := by
      rw [_root_.SimpleGraph.adjMatrix_apply] at z ⊢
      split at z
      next a => simp [a]
      exact (z rfl).elim
    apply (not_lt.mpr _) f
    rw [← d₁]
    exact single_le_sum (f := fun i => A i b) (fun _ _ => (adj_zero_one G _ _).1) s
  have z : (Λ y x * A) b a = 0 := by
    apply le_antisymm _ (link_adj_pos _ _ _ _)
    by_contra! i
    exact (not_lt.mpr (link_cross_return h (mem_across.mpr ⟨q.1,q.missing h⟩) l g.1 i)) f
  have v₁ : Λ x y a b = 0 := by rw [(link_symm x y).apply b a,link_apply,link_empty m]; simp
  have v₂ : Λ y x a b = 0 := by rw [link_apply,link_empty n]; simp
  simp only [shift_apply,Matrix.add_apply,symm_adj (link_symm x y),symm_adj (link_symm y x),
    v₁,v₂,link_adj_out m,link_adj_out n,e,z,add_zero,and_self]

lemma weight_sandwich (q : circuit G x u y v) (p : 0 < ω x y u v a b) :
    (A * d * A) a b = 1 := by
  obtain ⟨l,r,_⟩ := weight_sites p
  obtain ⟨f,w⟩ := mem_advances.mp l
  obtain ⟨g,z⟩ := mem_advances.mp r
  have t := (weight_away p).2.1
  have e : u ∈ common G x y := mem_common.mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩
  have k : v ∈ common G x y := mem_common.mpr ⟨q.2.2.2.2.2.symm,q.2.2.2.2.1⟩
  have n (i j : V) (m : i ∈ common G x y) (s : j ∈ common G x y) :
      A a i * A j b = 0 := by
    by_cases v : G.Adj a i
    · have h : ¬G.Adj j b := fun t' => t ⟨mem_tips.mpr ⟨f,i,m,v⟩,
        mem_tips.mpr ⟨g,j,common_symm G x y ▸ s,t'.symm⟩⟩
      simp [h]
    simp [v]
  rw [sandwich_impulse,n _ _ e k,n _ _ k e]
  simp [f.symm,g,(mem_across.mp z).2]

lemma weight_defect (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (p : 0 < ω x y u v a b) : 1 ≤ R d a b := by
  obtain ⟨s,t⟩ := weight_ends q p
  have e := distant_defect_lower h q s t
  rw [weight_sandwich q p,(weight_link_zero h q p).1,(weight_link_zero h q p).2] at e
  linarith only [e]

end Conway99.Correspondence
