module

public import Conway99.SquareSyzygyAxisBalance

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
lemma squareSyzygy_side_total (Y : ↥(𝓧)) (l : G.Adj i a)
    (m : G.Adj i b) (w : G.Adj a b) (x : V) :
    (∑ p : ↥(U), (Φ) h Y x a p.val) = ((Φ) h Y x * (A)) a i := by
  have t : Opposed G ((Φ) h Y x) := (squareSyzygy_field_member Y x).1
  rw [← t.exterior_sum l m w, ← sum_attach (exterior G i a b)]
  rfl

lemma SquareSyzygyAxis.cost_slice (r : SquareSyzygyAxis G i a b) (Y : ↥(𝓧)) :
    ∑ p, r.cost Y p =
      (∑ d : ↥(U), ((Φ) h Y (r.right d).val * (A)) i a) +
      (∑ c : ↥(U), ((Φ) h Y c.val * (A)) a b) +
      (∑ d : ↥(U), ((Φ) h Y (r.left (r.move d)).val * (A)) b i) := by
  simp only [Fintype.sum_prod_type, cost, sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← squareSyzygy_side_total Y r.ia.symm r.ab r.ib]
    exact Equiv.sum_comp r.left (fun l => (Φ) h Y (r.right d).val i l.val)
  · refine sum_congr rfl fun c _ => ?_
    have t : Opposed G ((Φ) h Y c.val) := (squareSyzygy_field_member Y c.val).1
    calc
      _ = ∑ p : ↥(exterior G b i a), (Φ) h Y c.val a p.val := by
        rw [← Equiv.sum_comp r.right]
        exact sum_congr rfl fun d _ => t.symm.apply _ _
      _ = _ := by
        rw [← t.exterior_sum r.ab.symm r.ib.symm r.ia.symm,
          squareSyzygy_exterior_rev (i:=b) (a:=a) (b:=i), ← sum_attach (exterior G b i a)]
        rfl
  · rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    have t : Opposed G ((Φ) h Y (r.left (r.move d)).val) :=
      (squareSyzygy_field_member Y _).1
    calc
      _ = ∑ c : ↥(U), (Φ) h Y (r.left (r.move d)).val b c.val :=
        sum_congr rfl fun c _ => t.symm.apply _ _
      _ = _ := by
        rw [← t.exterior_sum r.ib r.ia r.ab.symm,
          squareSyzygy_exterior_rev (i:=i) (a:=b) (b:=a), ← sum_attach (exterior G i a b)]
        rfl

end Conway99.Correspondence
