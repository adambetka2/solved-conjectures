module

public import Conway99.ReadingLimit
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G

local notation "K" => readingForce G
local notation "O" => reading G
local notation "D" => readingSpace G
local notation "M" => squareSpace G
local notation "H" => readingSilent G

local notation "R" => readingLayer G
local notation "Hn" => hiddenLayer G

def threeReadings (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (reading G).prod (((reading G).comp (contact G)).prod ((reading G).comp (readingForce G)))

noncomputable def threeRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank ℚ ((readingSpace G).map (threeReadings G))

noncomputable def threeRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank ℚ ((readingLayer G 2).map (readingForce G))

theorem reading_three_kernel (h : G.IsSRGWith 99 14 1 2) :
    R 2 = D ⊓ LinearMap.ker (threeReadings G) := by
  ext X
  rw [reading_step, reading_first h]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, threeReadings, LinearMap.prod_apply]
  constructor
  · rintro ⟨⟨⟨d,a⟩,_⟩,⟨_,b⟩,_,c⟩
    refine ⟨d,?_⟩
    change (O X,O (T X),O (K X)) = 0
    rw [a,b,c]
    rfl
  rintro ⟨d,e⟩
  have a : O X = 0 := congrArg Prod.fst e
  have b : O (T X) = 0 := congrArg (fun y => y.2.1) e
  have c : O (K X) = 0 := congrArg (fun y => y.2.2) e
  exact ⟨⟨⟨d,a⟩,a⟩,⟨reading_silent h (reading_contact h d),b⟩,
    reading_silent h (reading_force_silent h d a),c⟩

theorem reading_three_count (h : G.IsSRGWith 99 14 1 2) :
    threeRank G + finrank ℚ (R 2) = 1981 := by
  rw [reading_three_kernel h, ← reading_dimension h]
  exact restrict_rank D (threeReadings G)

theorem reading_three_defect (h : G.IsSRGWith 99 14 1 2) :
    threeRank G + threeRemainder G + finrank ℚ M = 1981 := by
  have t := reading_three_count h
  have r := reading_remainder h 2
  unfold threeRemainder
  omega

theorem reading_three_loss (h : G.IsSRGWith 99 14 1 2) :
    threeRank G + 90 ≤ 3 * 594 := by
  have a := reading_three_defect h
  have b := square_lower_nine h
  omega

theorem reading_three_targets (h : G.IsSRGWith 99 14 1 2) :
    301 ≤ finrank ℚ M ∧ finrank ℚ M ≤ 400 ↔
      1581 ≤ threeRank G + threeRemainder G ∧ threeRank G + threeRemainder G ≤ 1680 := by
  have t := reading_three_defect h
  omega

theorem reading_three_upper (h : G.IsSRGWith 99 14 1 2) (u : 1581 ≤ threeRank G) :
    finrank ℚ M ≤ 400 := by
  have t := reading_three_defect h
  omega

theorem reading_three_lower (h : G.IsSRGWith 99 14 1 2)
    (u : threeRank G + finrank ℚ (Hn 1) ≤ 1680 + finrank ℚ ↥(M ⊓ H)) :
    301 ≤ finrank ℚ M := by
  have t := reading_three_count h
  have a := (reading_interval h 1).1
  rw [show (1:ℕ) + 1 = 2 from rfl] at a
  omega

end Conway99.Correspondence
