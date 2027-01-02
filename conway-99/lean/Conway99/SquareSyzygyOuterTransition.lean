module

public import Conway99.SquareSyzygyOuterNodes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G

local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
variable {T U : Finset V}

local notation "W₀" => squareSyzygyOuterNodes G g t
local notation "P₀" => squareSyzygyLabels G g t

structure SquareSyzygyTransition (G : _root_.SimpleGraph V) (S T : Finset V) (i : V) : Prop where
  left : i ∈ S
  right : i ∈ T
  cross : ∀ ⦃j k⦄, j ∈ S → j ≠ i → k ∈ T → k ≠ i → G.Adj j k

local notation "T₁" => SquareSyzygyTransition G

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma SquareSyzygyTransition.reverse (s : (T₁) S T i) : (T₁) T S i :=
  ⟨s.right,s.left,fun _ _ m q u v => (s.cross u v m q).symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem SquareSyzygyTransition.tag (s : (T₁) S T i) (m : j ∈ S) (n : j ∈ T) :
    j = i := by
  by_contra v
  exact (s.cross m v n v).ne rfl

lemma SquareSyzygyTransition.different (s : (T₁) S T i) (m : S ∈ (W₀)) : S ≠ T := by
  rintro rfl
  obtain ⟨a,b,t,rfl⟩ := squareSyzygy_outer_root m s.left
  exact (mem_across.mp t.1).1.symm (s.tag (j:=a) (by simp) (by simp))

lemma SquareSyzygyTransition.target (h : G.IsSRGWith 99 14 1 2)
    (s : (T₁) {i,j,k} T i) (v : (L₀) i j k) (t : T ∈ (W₀)) :
    T = insert i (common G j k) := by
  have a : T.erase i = common G j k := by
    apply eq_of_subset_of_card_le
    · intro l m
      obtain ⟨p,q⟩ := mem_erase.mp m
      exact mem_common.mpr ⟨s.cross (by simp) (mem_across.mp v.1).1.symm q p,
        s.cross (by simp) (mem_across.mp v.swap.1).1.symm q p⟩
    rw [card_erase_of_mem s.right,squareSyzygy_outer_size t,two h v.flip.swap.1]
  rw [← a,insert_erase s.right]

theorem SquareSyzygyTransition.determined (h : G.IsSRGWith 99 14 1 2)
    (s : (T₁) S T i) (w : (T₁) S U i) (m : S ∈ (W₀))
    (p : T ∈ (W₀)) (q : U ∈ (W₀)) : T = U := by
  obtain ⟨j,k,l,rfl⟩ := squareSyzygy_outer_root m s.left
  exact (s.target h l p).trans (w.target h l q).symm

theorem squareSyzygy_outer_step (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : S ∈ (W₀)) (e : i ∈ S) :
    ∃ T ∈ (W₀), (T₁) S T i := by
  obtain ⟨j,k,s,rfl⟩ := squareSyzygy_outer_root m e
  obtain ⟨u,v,q⟩ := circuit_of_across h s.flip.swap.1
  refine ⟨{i,u,v},squareSyzygy_mem_outer.mpr ⟨_,_,_,s.diagonal h p q,rfl⟩,
    by simp,by simp,?_⟩
  intro a b l n w r
  simp only [mem_insert,mem_singleton] at l w
  have t : b ∈ common G j k := by
    rw [q.parents h,mem_insert,mem_singleton]
    exact w.resolve_left r
  rcases l.resolve_left n with rfl|rfl
  · exact (mem_common.mp t).1
  exact (mem_common.mp t).2

end Conway99.Correspondence
