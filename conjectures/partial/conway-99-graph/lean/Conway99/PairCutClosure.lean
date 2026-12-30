module

public import Conway99.PairCutFirst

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

omit [Fintype V] in
lemma pairCut_five (a b c d e : V) : ({a,b,c,d,e} : Finset V).card ≤ 6 := by
  have t := card_insert_le a ({b,c,d,e} : Finset V)
  have f := card_insert_le b ({c,d,e} : Finset V)
  have g := card_insert_le c ({d,e} : Finset V)
  have r := card_insert_le d ({e} : Finset V)
  rw [card_singleton] at r
  omega

theorem pairCut_pin_path (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (m : u ∈ S) (f : j ∈ S) :
    d₊ S ≤ 69 + d₊ (insert i S) := by
  obtain ⟨ij,uv,iu,uj,jv,vi⟩ := q
  have q : circuit G i u j v := ⟨ij,uv,iu,uj,jv,vi⟩
  obtain ⟨a₁,a,b⟩ := pairCut_mate h iu
  obtain ⟨b₁,c,d⟩ := pairCut_mate h vi.symm
  obtain ⟨_,va,ab,ja,jb⟩ := pairCut_mates_distinct h q a b c d
  have t := pairCut_remove h (i := i) (S := S) (B := {u,v,a₁,b₁,j}) (T := {a₁,j})
    (D := O i \ U i u) (by simp [ij,iu.ne,vi.ne.symm,a.ne,c.ne])
    (pairCut_five _ _ _ _ _) (by intro x m; simp only [mem_insert,mem_singleton] at m ⊢; tauto) (by
      intro y p z
      refine mem_sdiff.mpr ⟨p,fun r => ?_⟩
      have g := z u (by simp) (mem_advances.mp r).1
      simp [b.ne,uj.ne] at g)
    (by
      intro X p y k n
      exact pairCut_pin_advances h p iu m
        (Classical.byContradiction fun w => n (mem_sdiff.mpr ⟨k,w⟩)))
    (by
      intro X p z y k
      rcases mem_insert.mp k with rfl|w
      · exact pairCut_mate_zero h p m iu a b
      rw [mem_singleton.mp w]
      have r : PairCutLocal G X := p.1.1
      refine pairCut_opposite_sum h q p f ?_ ?_
      · rw [r.symm.apply u i,p.2 u m]
      exact pairCut_two_labels h r vi.symm c d
        (z v (by simp) (by simp [va,jv.ne.symm]))
        (z b₁ (by simp) (by simp [ab.symm,jb.symm])))
  rw [card_pair ja.symm,card_sdiff_of_subset (pairCut_advance_subset i u),
    Diagonal.count_across h,pairCut_advance_card h iu.ne] at t
  omega

theorem pairCut_pin_close (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (m : u ∈ S) (f : j ∈ S) (l : v ∈ S) :
    d₊ S ≤ 57 + d₊ (insert i S) := by
  have iu := q.2.2.1
  have uj := q.2.2.2.1
  have jv := q.2.2.2.2.1
  have vi := q.2.2.2.2.2
  obtain ⟨a₁,a,b⟩ := pairCut_mate h iu
  obtain ⟨b₁,c,d⟩ := pairCut_mate h vi.symm
  obtain ⟨ub,va,ab,ja,jb⟩ := pairCut_mates_distinct h q a b c d
  have t := pairCut_remove h (i := i) (S := S) (B := {u,v,a₁,b₁,j}) (T := {a₁,b₁,j})
    (D := O i \ (U i u ∪ U i v)) (by simp [q.1,iu.ne,vi.ne.symm,a.ne,c.ne])
    (pairCut_five _ _ _ _ _) (by intro x m; simp only [mem_insert,mem_singleton] at m ⊢; tauto) (by
      intro y p z
      refine mem_sdiff.mpr ⟨p,fun r => ?_⟩
      rcases mem_union.mp r with w|w
      · have g := z u (by simp) (mem_advances.mp w).1
        simp [b.ne,ub,uj.ne] at g
      have g := z v (by simp) (mem_advances.mp w).1
      simp [va,d.ne,jv.ne.symm] at g)
    (by
      intro X p y k n
      have r : y ∈ U i u ∪ U i v := Classical.byContradiction fun w =>
        n (mem_sdiff.mpr ⟨k,w⟩)
      rcases mem_union.mp r with w|w
      · exact pairCut_pin_advances h p iu m w
      exact pairCut_pin_advances h p vi.symm l w)
    (by
      intro X p _ y k
      rcases mem_insert.mp k with rfl|w
      · exact pairCut_mate_zero h p m iu a b
      rcases mem_insert.mp w with rfl|w'
      · exact pairCut_mate_zero h p l vi.symm c d
      rw [mem_singleton.mp w']
      have r : PairCutLocal G X := p.1.1
      exact pairCut_opposite_sum h q p f
        (by rw [r.symm.apply u i,p.2 u m]) (by rw [r.symm.apply v i,p.2 v l]))
  have r := card_union_add_card_inter (U i u) (U i v)
  rw [pairCut_double h q,card_singleton,pairCut_advance_card h iu.ne,
    pairCut_advance_card h vi.ne.symm] at r
  have w : U i u ∪ U i v ⊆ O i := union_subset (pairCut_advance_subset i u)
    (pairCut_advance_subset i v)
  rw [card_insert_of_notMem (show a₁ ∉ ({b₁,j} : Finset V) by simp [ab,ja.symm]),
    card_pair jb.symm,card_sdiff_of_subset w,Diagonal.count_across h] at t
  omega

end Conway99.Correspondence
