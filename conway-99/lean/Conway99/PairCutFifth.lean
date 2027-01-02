module

public import Conway99.PairCutModes
public import Conway99.EdgeNine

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

local notation "C₊" => fun S : Finset V => fun x : V => eigenColumns G (P S) x 3
local notation "C₋" => fun S : Finset V => fun x : V => eigenColumns G (P S) x (-4)

omit [Fintype V] [DecidableRel G.Adj] in
lemma pairCut_four_size (q : circuit G i u j v) :
    ({v,j,u,i} : Finset V).card = 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := q
  simp [a.symm,b.symm,c.ne.symm,d.ne.symm,e.ne.symm,f.ne]

theorem pairCut_point_witnesses (h : G.IsSRGWith 99 14 1 2) (x : V) :
    15 ≤ finrank ℚ (eigenColumns G (L₊) x 3) ∧
    5 ≤ finrank ℚ (eigenColumns G (L₊) x (-4)) := by
  have a := pairCut_modes_at h (S := ∅) (x := x) (by simp)
  dsimp only at a
  rw [← pairCut_pinned_empty]
  have b := square_lower_nine h
  have c := pairCut_dimension h
  rw [← pairCut_pinned_empty] at c
  rw [show (insert x (∅ : Finset V)).card = 1 from card_singleton _] at a
  omega

theorem pairCut_fifth_cost (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (n : x ∉ ({v,j,u,i} : Finset V)) :
    finrank ℚ (squareSpace G) ≤ 549 + finrank ℚ (eigenColumns G (P {v,j,u,i}) x 3) := by
  have t : (insert x ({v,j,u,i} : Finset V)).card = 5 := by
    rw [card_insert_of_notMem n,pairCut_four_size q]
  have a := (pairCut_modes_at h (show (insert x ({v,j,u,i} : Finset V)).card ≤ 7 by omega)).1
  have b := pairCut_read_exact (G := G) {v,j,u,i}
  have c := pairCut_read_square h q
  have d := pairCut_dimension h
  dsimp only at a b
  omega

theorem pairCut_fifth_test (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (n : x ∉ ({v,j,u,i} : Finset V)) (b : finrank ℚ (eigenColumns G (P {v,j,u,i}) x 3) ≤ 1) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := pairCut_fifth_cost h q n
  omega

theorem pairCut_fifth_witnesses (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (b : 551 ≤ finrank ℚ (squareSpace G)) (x : V) :
    2 ≤ finrank ℚ (eigenColumns G (P {v,j,u,i}) x 3) := by
  by_cases n : x ∈ ({v,j,u,i} : Finset V)
  · have c : eigenColumns G (P {v,j,u,i}) x 3 = P {v,j,u,i} := by
      refine le_antisymm inf_le_left ?_
      intro X p
      refine (eigenColumns_iff _ _ _).mpr ⟨p,fun y => ?_⟩
      have t : PairCutLocal G X := p.1.1
      rw [t.symm.apply x y,p.2 x n,mul_zero,_root_.SimpleGraph.adjMatrix_mul_apply]
      exact sum_eq_zero fun j _ => by rw [t.symm.apply x j,p.2 x n]
    rw [c]
    by_contra r
    have d := pairCut_square_test h q (by omega)
    omega
  have a := pairCut_fifth_cost h q n
  omega

theorem pairCut_mate_cost (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (n : x ∉ ({v,j,u,i} : Finset V)) (o : y ∉ ({v,j,u,i} : Finset V))
    (e : G.Adj x i) (a : G.Adj x y) (b : G.Adj i y) :
    finrank ℚ (squareSpace G) ≤ 548 + finrank ℚ (eigenColumns G (P {v,j,u,i}) x 3) := by
  let S : Finset V := {v,j,u,i}
  let B := insert y (insert x S)
  have size : B.card = 6 := by
    have t : y ∉ insert x S := fun k => (mem_insert.mp k).elim a.ne.symm o
    rw [show B = insert y (insert x S) from rfl,card_insert_of_notMem t,
      card_insert_of_notMem n,pairCut_four_size q]
  have f (X : Matrix V V ℚ) (p : X ∈ P S) (z : V) (m : z ∈ B) :
      columnShift G x 3 X z = 0 := by
    rcases mem_insert.mp m with rfl|u'
    · exact pairCut_mate_shift p (by simp [S]) e a b _
    rcases mem_insert.mp u' with rfl|w
    · have l : PairCutLocal G X := p.1.1
      rw [pairCut_near_shift l (.inl rfl),l.diag,mul_zero]
    exact pairCut_pin_shift h p w _ _
  have g := pairCut_mode_pin h (show B.card ≤ 7 by omega) (s := -4)
    (by norm_num) (by norm_num) f
  rw [show Module.End.eigenspace (A).mulVecLin (-4) = eigenspaceF G from rfl,finrank_eigenspaceF h] at g
  have r := pairCut_read_exact (G := G) S
  have c : pairCutRank G S ≤ 279 := pairCut_read_square h q
  have d := pairCut_dimension h
  dsimp only [S] at g r c
  omega

end Conway99.Correspondence
