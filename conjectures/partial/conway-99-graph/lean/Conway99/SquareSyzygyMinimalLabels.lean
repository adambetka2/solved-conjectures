module

public import Conway99.SquareSyzygyMinimalLinks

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
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

open TriangleForest
local notation "π₀" => projF G
local notation "m₀" => squareSyzygyTurnCost G g t
lemma squareSyzygy_minimal_cover (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (m : (n₀) i = 4) (d : circuit G j u k v)
    (l : G.Adj i x) : (n₀) x =
      (if x ∈ (K₀) i j k then 4 else 0) + (if x ∈ (K₀) i u v then 4 else 0) := by
  let f (z : V) : ℤ :=
    (if z ∈ (K₀) i j k then 4 else 0) + (if z ∈ (K₀) i u v then 4 else 0)
  have w := s.diagonal h p d
  have b : ∀ z ∈ G.neighborFinset i, f z ≤ (n₀) z := by
    intro z _
    unfold f
    split_ifs with a c c
    · rw [squareSyzygy_minimal_overlap h p q e s m d a c]
      norm_num
    · have l := squareSyzygy_minimal_cases h p q e (mem_inter.mp (s.links h p a)).1
      omega
    · have l := squareSyzygy_minimal_cases h p q e (mem_inter.mp (w.links h p c)).1
      omega
    · simp [squareSyzygyLoad]
  have y : ∑ z ∈ G.neighborFinset i, f z = ∑ z ∈ G.neighborFinset i, (n₀) z := by
    have r := (s.links h p).trans inter_subset_right
    have r' := (w.links h p).trans inter_subset_right
    simp only [f,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr r,
      inter_eq_right.mpr r',sum_const,s.four h,w.four h,squareSyzygy_minimal_load h p q e,m]
    norm_num
  exact ((sum_eq_sum_iff_of_le b).mp y x (by simpa using l)).symm

lemma squareSyzygy_minimal_separate (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (m : (n₀) i = 4) (l : G.Adj i x) : (n₀) x ≠ 12 := by
  have a : i ∈ (P₀) := by
    by_contra v
    rw [squareSyzygyLoad,squareSyzygy_empty_root v,card_empty] at m
    omega
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp a
  obtain ⟨u,v,d⟩ := circuit_of_across h s.flip.swap.1
  rw [squareSyzygy_minimal_cover h p q e s m d l]
  split_ifs <;> norm_num

theorem squareSyzygy_minimal_labels (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (m : i ∈ (P₀)) : (n₀) i = 4 := by
  rcases squareSyzygy_minimal_cases h p q e m with v|v
  · exact v
  have a : (12:ℤ) ∣ ∑ j ∈ G.neighborFinset i, (n₀) j := by
    refine dvd_sum ?_
    intro j l
    by_cases b : j ∈ (P₀)
    · rcases squareSyzygy_minimal_cases h p q e b with d|d
      · exact False.elim (squareSyzygy_minimal_separate h p q e d
          ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp l).symm v)
      rw [d]
    simp [squareSyzygyLoad,squareSyzygy_empty_root b]
  rw [squareSyzygy_minimal_load h p q e,v] at a
  omega

end Conway99.Correspondence
