module

public import Conway99.PairCutRemoval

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
local notation "P" => pairCutPinned G
local notation "d₊" => fun S : Finset V => finrank ℚ (pairCutPinned G S)

lemma pairCut_mate (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) :
    ∃ k, G.Adj i k ∧ G.Adj j k := by
  obtain ⟨k,w⟩ := Finset.card_eq_one.mp (Diagonal.one h e)
  exact ⟨k,Diagonal.mem_common.mp (show k ∈ Diagonal.common G i j by rw [w]; simp)⟩

lemma pairCut_mate_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P S) (m : j ∈ S)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    ∑ y ∈ U i k, X i y = 0 := by
  have t : PairCutLocal G X := p.1.1
  have x : X i j = 0 := by rw [t.symm.apply j i,p.2 j m]
  have c := pairCut_row_rule h t e a b
  rw [sum_eq_zero (s := U i j) fun _ w => pairCut_pin_advances h p e m w] at c
  linarith [pairCut_row_rule h t a e b.symm]

lemma pairCut_two_labels (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k)
    (z : ∀ y ∈ U i j, X i y = 0) (w : ∀ y ∈ U i k, X i y = 0) : X i j = 0 := by
  have c := pairCut_row_rule h p e a b
  have d := pairCut_row_rule h p a e b.symm
  rw [sum_eq_zero z] at c
  rw [sum_eq_zero w] at d
  linarith

lemma pairCut_opposite_sum (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (p : X ∈ P S) (m : j ∈ S) (a : X i u = 0) (b : X i v = 0) :
    ∑ y ∈ U i j, X i y = 0 := by
  have f := pairCut_advance_sum (show PairCutLocal G X from p.1.1) i j
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,pairCut_pin_sum h p m,
    q.parents h,sum_pair q.2.1,a,b,add_zero,add_zero] at f
  exact f.symm

theorem pairCut_pin_one (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (i : V) :
    d₊ S ≤ 83 + d₊ (insert i S) := by
  have a := pairCut_remove h (i := i) (B := ∅) (S := S) (T := ∅) (D := O i)
    (by simp) (by simp) (by simp) (fun _ m _ => m)
    (fun _ _ _ m n => (n m).elim) (fun _ _ _ _ m => (notMem_empty _ m).elim)
  rw [Diagonal.count_across h,card_empty] at a
  omega

theorem pairCut_pin_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) (m : j ∈ S) :
    d₊ S ≤ 70 + d₊ (insert i S) := by
  obtain ⟨k,a,b⟩ := pairCut_mate h e
  have c := pairCut_remove h (i := i) (S := S) (B := {j,k}) (T := {k})
    (D := O i \ U i j) (by simp [e.ne,a.ne]) (by rw [card_pair b.ne]; decide)
    (by simp) (by
      intro y p z
      refine mem_sdiff.mpr ⟨p,fun r => b.ne ?_⟩
      exact mem_singleton.mp (z j (by simp) (mem_advances.mp r).1))
    (by
      intro X p y t n
      exact pairCut_pin_advances h p e m (Classical.byContradiction fun v => n (mem_sdiff.mpr ⟨t,v⟩)))
    (by
      intro X p _ y t
      rw [mem_singleton.mp t]
      exact pairCut_mate_zero h p m e a b)
  rw [card_singleton,card_sdiff_of_subset (pairCut_advance_subset i j),Diagonal.count_across h,
    pairCut_advance_card h e.ne] at c
  omega

lemma pairCut_mates_distinct (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (a : G.Adj i a₁) (b : G.Adj u a₁)
    (c : G.Adj i b₁) (d : G.Adj v b₁) :
    u ≠ b₁ ∧ v ≠ a₁ ∧ a₁ ≠ b₁ ∧ j ≠ a₁ ∧ j ≠ b₁ := by
  have z := q.rot.missing h
  have ne : a₁ ≠ b₁ := by
    rintro rfl
    have d' := Diagonal.mem_common.mpr ⟨b,d⟩
    rw [q.rot.parents h,mem_insert,mem_singleton] at d'
    rcases d' with rfl|rfl
    · exact q.missing h a
    exact a.ne rfl
  exact ⟨fun t => z (t.symm ▸ d.symm),fun t => z (t.symm ▸ b),ne,
    fun t => q.missing h (t.symm ▸ a),fun t => q.missing h (t.symm ▸ c)⟩

end Conway99.Correspondence
