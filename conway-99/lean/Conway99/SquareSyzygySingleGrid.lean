module

public import Conway99.SquareSyzygyFourTips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "D₀" => SquareSyzygySingle G g t
local notation "B₀" => squareSyzygyLinks G

lemma squareSyzygy_matched_iff : SquareSyzygyMatched G i j k ↔
    0 < Diagonal.turn G i j k := by
  rw [Diagonal.turn,hit_pos]
  constructor
  · rintro ⟨a,v,b,w,m⟩
    exact ⟨b,mem_tips.mpr ⟨(mem_common.mp w).1,a,v,m.symm⟩,(mem_common.mp w).2⟩
  rintro ⟨b,w,kb⟩
  obtain ⟨ib,a,v,l⟩ := mem_tips.mp w
  exact ⟨a,v,b,mem_common.mpr ⟨ib,kb⟩,l.symm⟩

theorem SquareSyzygyLevel.forced_turns (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (u : (D₀) i j k) (v : 0 < Diagonal.turn G i j k) :
    Diagonal.turn G j i k = 2 ∧ Diagonal.turn G k i j = 2 := by
  have a := s.single_matched h p u (squareSyzygy_matched_iff.mpr v)
  rw [Diagonal.turn_symm h j k i,Diagonal.turn_symm h k j i] at a
  have l := Diagonal.turn_bounds h s.flip.1 k
  have r := Diagonal.turn_bounds h s.swap.flip.1 j
  omega

theorem SquareSyzygyLevel.two_grid (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (u : (D₀) i j k) (v : (D₀) j i k) (m : 0 < Diagonal.turn G i j k) :
    Diagonal.frame G i j k ∈ Diagonal.grids G := by
  have ⟨l,r⟩ := s.forced_turns h p u m
  have a := s.flip.forced_turns h p v (by omega)
  exact Diagonal.triple_grid h s.1 s.2.1 ⟨a.1,l,r⟩

theorem SquareSyzygyLevel.three_single (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (u : (D₀) i j k) (v : (D₀) j i k) (w : (D₀) k i j)
    (m : Diagonal.frame G i j k ∉ Diagonal.grids G) :
    Diagonal.turn G i j k = 0 ∧ Diagonal.turn G j i k = 0 ∧ Diagonal.turn G k i j = 0 := by
  have l := Diagonal.turn_bounds h s.1 k
  have q := Diagonal.turn_bounds h s.flip.1 k
  have z := Diagonal.turn_bounds h s.swap.flip.1 j
  have a : ¬ 0 < Diagonal.turn G i j k := fun n => m (s.two_grid h p u v n)
  have b := s.flip.forced_turns h p v
  have c := s.swap.flip.forced_turns h p w
  rw [Diagonal.turn_symm h i k j] at c
  omega

end Conway99.Correspondence
