module

public import Conway99.PairCutRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}

lemma pairCut_advance_subset (i j : V) : U i j ⊆ O i :=
  fun _ m => (mem_advances.mp m).2

lemma pairCut_advance_card (h : G.IsSRGWith 99 14 1 2) (n : i ≠ j) :
    (U i j).card = 12 := by
  let D := Diagonal.common G i j
  have b : D ⊆ N j := fun _ m => (G.mem_neighborFinset _ _).mpr (Diagonal.mem_common.mp m).2
  have t : U i j = (N j \ D).erase i := by
    ext x
    simp [mem_advances,D,ne_comm]
    tauto
  have g : (N j).card = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
  rw [t]
  by_cases e : G.Adj i j
  · have a : i ∈ N j \ D := by simp [D,e.symm]
    rw [card_erase_of_mem a,card_sdiff_of_subset b,g,show D.card = 1 from Diagonal.one h e]
  have a : i ∉ N j \ D := by simp [show ¬ G.Adj j i from fun f => e f.symm]
  rw [erase_eq_of_notMem a,card_sdiff_of_subset b,g,
    show D.card = 2 from Diagonal.two h (Diagonal.mem_across.mpr ⟨n,e⟩)]

lemma pairCut_overlap (h : G.IsSRGWith 99 14 1 2) (n : i ≠ j) (x : V) :
    (U x i ∩ U x j).card ≤ 2 := by
  have s : U x i ∩ U x j ⊆ Diagonal.common G i j := by
    intro k t
    obtain ⟨a,b⟩ := mem_inter.mp t
    exact Diagonal.mem_common.mpr ⟨(mem_advances.mp a).1,(mem_advances.mp b).1⟩
  apply (card_le_card s).trans
  by_cases e : G.Adj i j
  · rw [Diagonal.one h e]; decide
  rw [Diagonal.two h (Diagonal.mem_across.mpr ⟨n,e⟩)]

lemma pairCut_double (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) :
    U i u ∩ U i v = {j} := by
  have e := q.rot.parents h
  ext k
  constructor
  · intro t
    obtain ⟨a,b⟩ := mem_inter.mp t
    have d := Diagonal.mem_common.mpr ⟨(mem_advances.mp a).1,(mem_advances.mp b).1⟩
    rw [e,mem_insert,mem_singleton] at d
    exact mem_singleton.mpr (d.resolve_right
      (Diagonal.mem_across.mp (mem_advances.mp a).2).1.symm)
  intro t
  have d := Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩
  rw [mem_singleton.mp t]
  exact mem_inter.mpr ⟨mem_advances.mpr ⟨q.2.2.2.1,d⟩,
    mem_advances.mpr ⟨q.2.2.2.2.1.symm,d⟩⟩

lemma pairCut_vacant (h : G.IsSRGWith 99 14 1 2) (n : i ∉ B) (t : B.card ≤ 6) :
    ∃ z ∈ O i, ∀ y ∈ B, ¬ G.Adj y z := by
  let W := B.biUnion (U i)
  have f : W.card ≤ 72 := by
    apply (card_biUnion_le).trans
    have e (y : V) (m : y ∈ B) : (U i y).card = 12 :=
      pairCut_advance_card h (fun r => n (r.symm ▸ m))
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
    omega
  obtain ⟨z,a,b⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show W.card < (O i).card by rw [Diagonal.count_across h]; omega)
  exact ⟨z,a,fun y m e => b (mem_biUnion.mpr ⟨y,m,mem_advances.mpr ⟨e,a⟩⟩)⟩

lemma pairCut_private (h : G.IsSRGWith 99 14 1 2) (n : i ∉ B) (t : B.card ≤ 6)
    (m : j ∈ B) : ∃ z ∈ U i j, ∀ y ∈ B, G.Adj y z → y = j := by
  let W := (B.erase j).biUnion fun y => U i j ∩ U i y
  have f : W.card ≤ 10 := by
    apply card_biUnion_le.trans
    have a (y : V) (w : y ∈ B.erase j) : (U i j ∩ U i y).card ≤ 2 :=
      pairCut_overlap h (mem_erase.mp w).1.symm i
    apply (sum_le_sum a).trans
    rw [sum_const,smul_eq_mul,card_erase_of_mem m]
    omega
  have ne : i ≠ j := fun c => n (c.symm ▸ m)
  obtain ⟨z,a,b⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show W.card < (U i j).card by rw [pairCut_advance_card h ne]; omega)
  refine ⟨z,a,fun y v e => ?_⟩
  by_contra d
  exact b (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨d,v⟩,
    mem_inter.mpr ⟨a,mem_advances.mpr ⟨e,(mem_advances.mp a).2⟩⟩⟩)

end Conway99.Correspondence
