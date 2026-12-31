module

public import Conway99.BalancedCancellation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

def squareSyzygyTriples (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (univ : Finset V).powersetCard 3 \ G.cliqueFinset 3

local notation "T" => squareSyzygyTriples G

theorem squareSyzygy_count (h : G.IsSRGWith 99 14 1 2) :
    (T).card = 156618 := by
  have a : G.cliqueFinset 3 ⊆ (univ : Finset V).powersetCard 3 :=
    fun s e => mem_powersetCard.mpr
      ⟨subset_univ _,(_root_.SimpleGraph.mem_cliqueFinset_iff.mp e).card_eq⟩
  have b : (G.cliqueFinset 3).card = 231 := by
    simpa only [Face,Fintype.card_coe] using face_count h
  rw [squareSyzygyTriples,card_sdiff_of_subset a,b,card_powersetCard,card_univ,h.card]
  decide

lemma squareSyzygy_ordering (s : ↥(T)) :
    ∃ p : V × V × V, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      s.val = {p.1,p.2.1,p.2.2} := by
  have c := (mem_powersetCard.mp (mem_sdiff.mp s.property).1).2
  obtain ⟨i,j,k,a,b,d,e⟩ := card_eq_three.mp c
  exact ⟨(i,j,k),a,b,d,e⟩

noncomputable def squareSyzygyOrder (s : ↥(T)) :=
  Classical.choose (squareSyzygy_ordering s)

lemma squareSyzygy_order (s : ↥(T)) :
    let p := squareSyzygyOrder s
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ s.val = {p.1,p.2.1,p.2.2} :=
  Classical.choose_spec (squareSyzygy_ordering s)

def squareSyzygyAt (H : Finset V) (P : Submodule ℚ (Matrix V V ℚ)) (i : V) :
    (↥H → P) →ₗ[ℚ] Matrix V V ℚ where
  toFun X := if a : i ∈ H then (X ⟨i,a⟩).val else 0
  map_add' _ _ := by split <;> simp
  map_smul' _ _ := by split <;> simp

variable {P : Submodule ℚ (Matrix V V ℚ)}

local notation "L" => squareSyzygyAt H P

def squareSyzygyTerm (H : Finset V) (P : Submodule ℚ (Matrix V V ℚ)) (i j k : V) :
    (↥H → P) →ₗ[ℚ] ℚ where
  toFun X := squareSyzygyAt H P i X j k + squareSyzygyAt H P j X k i +
    squareSyzygyAt H P k X i j
  map_add' X Y := by simp only [map_add,Matrix.add_apply]; abel
  map_smul' c X := by simp only [map_smul,Matrix.smul_apply,smul_add,RingHom.id_apply]

noncomputable def squareSyzygyMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (P : Submodule ℚ (Matrix V V ℚ)) :
    (↥H → P) →ₗ[ℚ] (↥(squareSyzygyTriples G) → ℚ) :=
  LinearMap.pi fun s =>
    let t := squareSyzygyOrder s
    squareSyzygyTerm H P t.1 t.2.1 t.2.2

lemma squareSyzygy_mode (h : G.IsSRGWith 99 14 1 2) : U ≤ Q := by
  refine sup_le ?_ ?_ <;> rintro _ ⟨X,_,rfl⟩ <;> exact (sign_proj h).map_mem X

omit [Fintype V] in
lemma squareSyzygy_member (X : ↥H → P) (i : V) : L i X ∈ P := by
  change (if a : i ∈ H then (X ⟨i,a⟩).val else 0) ∈ P
  split
  · exact (X _).property
  exact P.zero_mem

end Conway99.Correspondence
