module

public import Conway99.SquareSyzygyTipLoads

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

theorem SquareSyzygyLevel.tip_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (s : (L₀) i j k)
    (m : SquareSyzygyMatched G i j k) (v : ((R₀) i).card < 8)
    (n : x ∈ common G i j) : 8 ≤ (n₀) x := by
  obtain ⟨a,l,b,u,w⟩ := m
  obtain ⟨r,c,d,rfl,rfl,z⟩ := s.chart h l u w
  rw [(r.first_square c).parents h,mem_insert,mem_singleton] at n
  unfold squareSyzygyLoad
  rcases n with rfl|rfl
  · exact_mod_cast z.axis_load h p q v
  exact_mod_cast z.side_load h p q v

theorem SquareSyzygyLevel.single_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (s : (L₀) i j k)
    (m : SquareSyzygyMatched G i j k) (v : ((R₀) i).card < 8) :
    3 * (n₀) i + 20 ≤ ∑ j ∈ G.neighborFinset i, (n₀) j := by
  have a : SquareSyzygyMatched G i k j := by
    obtain ⟨a,l,b,u,w⟩ := m
    exact ⟨b,u,a,l,w.symm⟩
  have l := squareSyzygy_single_size h p s (s.root_single h p v)
  calc
    _ = ∑ _ ∈ (K₀) i j k, (8:ℤ) := by
      rw [sum_const,s.four h,l]
      norm_num
    _ ≤ ∑ x ∈ (K₀) i j k, (n₀) x := by
      refine sum_le_sum ?_
      intro x u
      rcases mem_union.mp u with b|b
      · exact s.tip_load h p q m v b
      exact s.swap.tip_load h p q a v b
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((s.links h p).trans inter_subset_right)
      (fun x _ _ => Int.natCast_nonneg _)

theorem squareSyzygy_load_minimum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : i ∈ (P₀)) :
    3 * (n₀) i + 20 ≤ ∑ j ∈ G.neighborFinset i, (n₀) j := by
  by_cases n : 8 ≤ ((R₀) i).card
  · exact squareSyzygy_repeated_load h p q n
  by_cases v : ∃ j k, (L₀) i j k ∧ SquareSyzygyMatched G i j k
  · obtain ⟨j,k,s,m⟩ := v
    exact s.single_load h p q m (lt_of_not_ge n)
  exact squareSyzygy_unmatched_load h p a (fun j k s m => v ⟨j,k,s,m⟩)

end Conway99.Correspondence
