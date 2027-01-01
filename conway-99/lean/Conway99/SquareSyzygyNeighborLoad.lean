module

public import Conway99.SquareSyzygyLoadTransfer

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
variable {c d e f w l : V}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

open scoped Classical
local notation "s₀" => squareSyzygyTurnRows G g t
local notation "n₀" => squareSyzygyLoad G g t
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)
local notation "w₀" => squareSyzygyShare G

theorem squareSyzygy_share_total (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (i : V) :
    8 * (n₀) i - 2 * (m₀) i ≤ ∑ a ∈ G.neighborFinset i, (n₀) a := by
  have v := squareSyzygy_load_transfer (t:=t) h p i ((w₀) i)
  calc
    _ = ∑ z ∈ (R₀) i, ((8:ℤ) - 2 * (τ₀) i z.1 z.2) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
        squareSyzygyTurnCost,squareSyzygyLoad]
      ring
    _ = ∑ z ∈ (R₀) i, ∑ b ∈ common G i z.1, (w₀) i b z.2 := by
      refine sum_congr rfl ?_
      rintro ⟨j,k⟩ l
      exact ((squareSyzygy_root_pair.mp l).shares h).symm
    _ ≤ _ := by
      rw [v]
      refine sum_le_sum ?_
      intro a m
      have l := squareSyzygy_square_shares (t:=t) h p ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
      refine le_trans (le_of_eq ?_) l
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro z _
      split
      · rfl
      next a => rw [squareSyzygyShare,ite_eq_right a]

theorem squareSyzygy_repeated_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : 8 ≤ ((R₀) i).card) :
    3 * (n₀) i + 20 ≤ ∑ j ∈ G.neighborFinset i, (n₀) j := by
  have v := squareSyzygy_share_total (t:=t) h p i
  have l := squareSyzygy_turn_cost h p q a
  omega

theorem squareSyzygy_unmatched_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : i ∈ (P₀))
    (q : ∀ j k, (L₀) i j k → ¬SquareSyzygyMatched G i j k) :
    3 * (n₀) i + 20 ≤ ∑ j ∈ G.neighborFinset i, (n₀) j := by
  have a : (m₀) i = 0 := by
    refine sum_eq_zero ?_
    rintro ⟨j,k⟩ b
    have s := squareSyzygy_root_pair.mp b
    have u := Diagonal.turn_bounds h s.1 k
    have e := squareSyzygy_matched_iff.not.mp (q j k s)
    dsimp only
    omega
  have v := squareSyzygy_share_total (t:=t) h p i
  have l : 4 ≤ (n₀) i := by
    unfold squareSyzygyLoad
    exact_mod_cast squareSyzygy_root_four h p m
  omega

end Conway99.Correspondence
