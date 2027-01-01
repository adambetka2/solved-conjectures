module

public import Conway99.SquareSyzygyMinimalLoad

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
theorem squareSyzygy_minimal_cases (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (m : i ∈ (P₀)) : (n₀) i = 4 ∨ (n₀) i = 12 := by
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  by_cases a : ((R₀) i).card < 8
  · exact Or.inl (squareSyzygy_single_size h p s (s.root_single h p a))
  have v := squareSyzygy_share_total (t:=t) h p i
  rw [squareSyzygy_minimal_load h p q e] at v
  have b := squareSyzygy_turn_ratio h p q i
  right
  by_cases r : ((R₀) i).card < 12
  · have c : (∑ z ∈ (R₀) i, Diagonal.turn G i z.1 z.2) ≤ ∑ _ ∈ (R₀) i, (1:ℤ) := by
      refine sum_le_sum ?_
      rintro ⟨j,k⟩ l
      have u := squareSyzygy_root_pair.mp l
      have w : (τ₀) i j k ≠ 2 := fun w => (not_le_of_gt r) (u.double_twelve h p q w)
      have d := Diagonal.turn_bounds h u.1 k
      dsimp only
      omega
    rw [sum_const,nsmul_eq_mul] at c
    unfold squareSyzygyLoad squareSyzygyTurnCost at v
    omega
  unfold squareSyzygyLoad at v b ⊢
  omega

theorem squareSyzygy_minimal_clear (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (v : (n₀) i = 4) : ¬SquareSyzygyMatched G i j k := by
  intro m
  have a : SquareSyzygyMatched G i k j := by
    obtain ⟨a,l,b,u,w⟩ := m
    exact ⟨b,u,a,l,w.symm⟩
  have d : ((R₀) i).card < 8 := by unfold squareSyzygyLoad at v; omega
  have y : 48 ≤ 3 * (n₀) i + 20 := calc
    _ = ∑ _ ∈ (K₀) i j k, (12:ℤ) := by rw [sum_const,s.four h]; norm_num
    _ ≤ ∑ x ∈ (K₀) i j k, (n₀) x := by
      refine sum_le_sum ?_
      intro x u
      have w := squareSyzygy_minimal_cases h p q e (mem_inter.mp (s.links h p u)).1
      rcases mem_union.mp u with b|b
      · have z := s.tip_load h p q m d b
        omega
      have z := s.swap.tip_load h p q a d b
      omega
    _ ≤ ∑ x ∈ G.neighborFinset i, (n₀) x :=
      sum_le_sum_of_subset_of_nonneg ((s.links h p).trans inter_subset_right)
        (fun x _ _ => Int.natCast_nonneg _)
    _ = _ := squareSyzygy_minimal_load h p q e i
  omega

end Conway99.Correspondence
