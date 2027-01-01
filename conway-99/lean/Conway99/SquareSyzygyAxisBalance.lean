module

public import Conway99.SquareSyzygyAxisStep

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
variable {h : G.IsSRGWith 99 14 1 2}
local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓧" => squareSyzygyFields h univ
local notation "κ₀" => LinearMap.ker (squareSyzygyBlockTest h univ)
variable {r : SquareSyzygyAxis G i a b} {c d e l : ↥(exterior G i a b)}

local notation "Φ" => squareSyzygyFieldAt (V:=V)

local notation "U" => exterior G i a b
lemma SquareSyzygyAxis.cost_potential (r : SquareSyzygyAxis G i a b) (Y : ↥(𝓧)) :
    ∃ F : (↥(U) × ↥(U)) → ℚ,
      ∀ p, r.step p ≠ p → r.cost Y p = F p - F (r.step p) := by
  obtain ⟨f,w⟩ := squareSyzygy_field_moves Y
  exact ⟨fun p => f {i,(r.left p.1).val,(r.right p.2).val},
    fun p => r.cost_difference Y f w p⟩

theorem SquareSyzygyAxis.cost_balance (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) (w : (↥(U) × ↥(U)) → ℚ) (u : ∀ p, w (r.step p) = w p) :
    ∑ p, w p * r.cost Y p =
      ∑ p, if r.step p = p then w p * r.cost Y p else 0 := by
  obtain ⟨F,z⟩ := r.cost_potential Y
  refine sub_eq_zero.mp ?_
  rw [← sum_sub_distrib]
  calc
    _ = ∑ p, (w p * F p - w (r.step p) * F (r.step p)) := by
      refine sum_congr rfl fun p _ => ?_
      split
      · next e => rw [e]; ring
      · next e => rw [z p e, u p]; ring
    _ = 0 := by
      rw [sum_sub_distrib,Equiv.sum_comp r.step (fun p => w p * F p),sub_self]

theorem SquareSyzygyAxis.cost_cancel (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) (w : (↥(U) × ↥(U)) → ℚ) (u : ∀ p, w (r.step p) = w p)
    (v : ∀ d, r.move d = d → w (d,d) = 0) :
    ∑ p, w p * r.cost Y p = 0 := by
  rw [r.cost_balance Y w u]
  refine sum_eq_zero fun ⟨c,d⟩ _ => ?_
  split
  · next e =>
      have a : c = d := congrArg Prod.snd e
      subst c
      rw [v d (congrArg Prod.fst e),zero_mul]
  · rfl

end Conway99.Correspondence
