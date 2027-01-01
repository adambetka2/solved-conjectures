module

public import Conway99.SquareSyzygyRootPairs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

noncomputable def squareSyzygyRepeat (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) : ℤ :=
  if 8 ≤ (squareSyzygyRootPairs G g t i).card then 1 else 0

noncomputable def squareSyzygyShortfall (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) : ℤ :=
  max (8 - hit G (squareSyzygyLabels G g t) i) 0

def SquareSyzygyOffGrids (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  ∀ i j k, SquareSyzygyLevel G g t i j k → Diagonal.frame G i j k ∉ Diagonal.grids G

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

lemma squareSyzygy_repeat_nonneg (i : V) : 0 ≤ (r₀) i := by
  unfold squareSyzygyRepeat
  split <;> simp

lemma SquareSyzygyLevel.no_matched_pair (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : SquareSyzygyOffGrids G g t)
    (s : (L₀) i j k) (m : ((R₀) j).card < 8) :
    Diagonal.turn G i j k ≤ 2 * (r₀) i := by
  rw [squareSyzygyRepeat]
  split
  · have a := Diagonal.turn_bounds h s.1 k
    omega
  rename_i a
  have b : ¬ 0 < Diagonal.turn G i j k := fun l =>
    q _ _ _ s (s.two_grid h p (s.root_single h p (by omega)) (s.flip.root_single h p m) l)
  omega

lemma SquareSyzygyLevel.two_small (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : SquareSyzygyOffGrids G g t)
    (s : (L₀) i j k) (m : ((R₀) j).card < 8) (n : ((R₀) k).card < 8) :
    (d₀) i = 0 := by
  have a := s.inside h p
  have b := s.flip.swap.no_matched_pair h p q n
  have c := s.swap.flip.swap.no_matched_pair h p q m
  rw [squareSyzygyRepeat,ite_eq_right (not_le_of_gt m)] at b
  rw [squareSyzygyRepeat,ite_eq_right (not_le_of_gt n)] at c
  rw [squareSyzygyShortfall]
  omega

theorem SquareSyzygyLevel.repeat_bound (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : SquareSyzygyOffGrids G g t) (s : (L₀) i j k) :
    (2 - (r₀) i) * (d₀) i ≤ 4 * ((r₀) j + (r₀) k) := by
  have b := squareSyzygy_repeat_nonneg (G:=G) (g:=g) (t:=t) j
  have c := squareSyzygy_repeat_nonneg (G:=G) (g:=g) (t:=t) k
  by_cases a : ((R₀) i).card < 8
  · have u := s.flip.no_matched_pair h p q a
    have v := s.swap.flip.no_matched_pair h p q a
    have l := s.inside h p
    rw [Diagonal.turn_symm h j k i,Diagonal.turn_symm h k j i] at l
    rw [squareSyzygyRepeat,ite_eq_right (not_le_of_gt a),squareSyzygyShortfall]
    omega
  rw [squareSyzygyRepeat,ite_eq_left (le_of_not_gt a)]
  by_cases l : (r₀) j + (r₀) k = 0
  · have e (x : V) (w : (r₀) x = 0) : ((R₀) x).card < 8 := by
      unfold squareSyzygyRepeat at w
      split at w <;> omega
    rw [s.two_small h p q (e j (by omega)) (e k (by omega))]
    omega
  have e := s.degree h p
  rw [squareSyzygyShortfall]
  omega

end Conway99.Correspondence
