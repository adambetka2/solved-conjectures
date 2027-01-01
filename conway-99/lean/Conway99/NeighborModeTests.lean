module

public import Conway99.NeighborModeAxes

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
variable {r s : ℚ}
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G
local notation "D₁" => neighborModePinned G

theorem neighborMode_pins (h : G.IsSRGWith 99 14 1 2)
    {n : ℕ} (q : NeighborModeAxes G x S n) :
    finrank ℚ (squareSpace G) ≤ 200 + 69*n + finrank ℚ (D₁ x 3 S) ∧
    finrank ℚ (squareSpace G) ≤ 330 + 49*n + finrank ℚ (D₁ x (-4) S) := by
  have a := neighborMode_bounds h x
  have b := neighborMode_axes_cost h (r := 3) (.inl rfl) q
  have c := neighborMode_axes_cost h (r := -4) (.inr rfl) q
  rw [ite_eq_left rfl] at b
  rw [ite_eq_right (by norm_num : (-4 : ℚ) ≠ 3)] at c
  omega

theorem neighborMode_one_axis (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) :
    20 ≤ finrank ℚ (D₁ x 3 {z,y}) := by
  have t : NeighborModeAxes G x ∅ 0 := by constructor <;> simp
  have b := (neighborMode_pins h (neighborMode_axes_add t e f g (by simp) (by simp))).1
  change 20 ≤ finrank ℚ (D₁ x 3 (insert z (insert y ∅)))
  have c := square_lower_nine h
  omega

theorem neighborMode_five_axes (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S 5)
    (b : 551 ≤ finrank ℚ (squareSpace G)) :
    6 ≤ finrank ℚ (D₁ x 3 S) := by
  have t := (neighborMode_pins h q).1
  omega

theorem neighborMode_four_axes (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S 4)
    (b : 551 ≤ finrank ℚ (squareSpace G)) :
    25 ≤ finrank ℚ (D₁ x (-4) S) := by
  have t := (neighborMode_pins h q).2
  omega

theorem neighborMode_seven_labels (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S 3) (e : G.Adj x y) :
    finrank ℚ (squareSpace G) ≤ 447 + finrank ℚ (D₁ x 3 (insert y S)) := by
  have t := (neighborMode_pins h q).1
  have c := neighborMode_split (G := G) x 3 S y
  have v : (D₁ x 3 S).map (pairCutColumn y) ≤ localModes G 3 x := by
    rintro _ ⟨X,p,rfl⟩
    exact neighborMode_column h (.inl rfl) p.1 e
  have a := Submodule.finrank_mono v
  rw [show finrank ℚ (localModes G 3 x) = 40 from (local_dimensions h x).1] at a
  omega

theorem neighborMode_axes_upper (h : G.IsSRGWith 99 14 1 2)
    (t : (NeighborModeAxes G x S 5 ∧ finrank ℚ (D₁ x 3 S) ≤ 5) ∨
      (NeighborModeAxes G x S 4 ∧ finrank ℚ (D₁ x (-4) S) ≤ 24)) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  rcases t with ⟨q,b⟩|⟨q,b⟩
  · have a := (neighborMode_pins h q).1
    omega
  have a := (neighborMode_pins h q).2
  omega

theorem neighborMode_axes_cross (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S 3) (e : G.Adj x y)
    (t : finrank ℚ (D₁ x 3 (insert y S)) ≤ 2) :
    finrank ℚ (squareSpace G) < 450 := by
  have a := neighborMode_seven_labels h q e
  omega

end Conway99.Correspondence
