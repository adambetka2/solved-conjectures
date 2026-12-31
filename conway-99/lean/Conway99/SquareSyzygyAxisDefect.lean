module

public import Conway99.SquareSyzygyAxisSums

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
lemma squareSyzygy_field_normal (Y : ↥(𝓧)) (l : G.Adj i a)
    (m : G.Adj i b) (w : G.Adj a b) :
    ((Φ) h Y i * (A)) a b = 0 := by
  obtain ⟨f,wf⟩ := Y.property
  have t := congrFun wf ⟨i,mem_univ i⟩
  change ((Y.val ⟨i,mem_univ i⟩).val * (A)) a b = 0
  rw [← t]
  exact (squareSyzygy_canonical _ f).2.2 a b l m w

noncomputable def SquareSyzygyAxis.wing (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) (d : ↥(U)) : ℚ :=
  (Φ) h Y b (r.move d).val a + (Φ) h Y i b (r.left (r.move d)).val +
  (Φ) h Y a i (r.right d).val

theorem SquareSyzygyAxis.wing_zero (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) : ∑ d, r.wing Y d = 0 := by
  have t : Opposed G ((Φ) h Y b) := (squareSyzygy_field_member Y b).1
  have w : (∑ d : ↥(U), (Φ) h Y b (r.move d).val a) =
      (∑ d : ↥(U), (Φ) h Y b a d.val) := by
    rw [← Equiv.sum_comp r.move (fun d => (Φ) h Y b a d.val)]
    exact sum_congr rfl fun d _ => t.symm.apply _ _
  have x : (∑ d : ↥(U), (Φ) h Y i b (r.left (r.move d)).val) = 0 := by
    rw [Equiv.sum_comp r.move (fun d => (Φ) h Y i b (r.left d).val),
      Equiv.sum_comp r.left (fun d => (Φ) h Y i b d.val)]
    have u : Opposed G ((Φ) h Y i) := (squareSyzygy_field_member Y i).1
    rw [← squareSyzygy_field_normal Y r.ib r.ia r.ab.symm,
      ← u.exterior_sum r.ab r.ia.symm r.ib.symm,
      squareSyzygy_exterior_rev (i:=a) (a:=b) (b:=i), ← sum_attach (exterior G a i b)]
    rfl
  simp only [wing,sum_add_distrib,w,x,Equiv.sum_comp r.right (fun d => (Φ) h Y a i d.val)]
  rw [squareSyzygy_side_total Y r.ia r.ib r.ab b,
    squareSyzygy_field_normal Y r.ab.symm r.ib.symm r.ia.symm,
    squareSyzygy_side_total Y r.ib.symm r.ab.symm r.ia a,
    squareSyzygy_field_normal Y r.ia.symm r.ab r.ib,add_zero,add_zero]

lemma SquareSyzygyAxis.cost_fixed (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) :
    ∑ p, r.cost Y p = ∑ d, if r.move d = d then r.cost Y (d,d) else 0 := by
  have w := r.cost_balance Y (fun _ => 1) (fun _ => rfl)
  simp only [one_mul,Fintype.sum_prod_type] at w
  rw [Fintype.sum_prod_type,w,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single d]
  · simp [step]
  · intro c _ n
    split
    · next e => exact False.elim (n (congrArg Prod.snd e))
    rfl
  simp

theorem SquareSyzygyAxis.edge_balance (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) :
      (∑ d : ↥(U), ((Φ) h Y (r.right d).val * (A)) i a) +
      (∑ c : ↥(U), ((Φ) h Y c.val * (A)) a b) +
      (∑ d : ↥(U), ((Φ) h Y (r.left (r.move d)).val * (A)) b i) =
      ∑ d, if r.move d = d then r.cost Y (d,d) else 0 :=
  (r.cost_slice Y).symm.trans (r.cost_fixed Y)

end Conway99.Correspondence
