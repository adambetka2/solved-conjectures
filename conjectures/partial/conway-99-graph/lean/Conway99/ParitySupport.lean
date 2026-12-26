module

public import Conway99.ParityCorners
public import Conway99.SquareDefects

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

variable {c : V → ZMod 2}

def cornerSupport (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun x => 6 ≤ (exceptional G x).card + (excess G x).card

lemma corner_iff :
    x ∈ cornerSupport G ↔ 6 ≤ (exceptional G x).card + (excess G x).card := by
  simp [cornerSupport]

theorem TriangleParity.support (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2) :
    lit c ⊆ cornerSupport G := by
  intro x m
  obtain ⟨r⟩ := any_chart h x
  exact corner_iff.mpr (r.parity_corners p (mem_lit.mp m))

lemma corner_min (h : G.IsSRGWith 99 14 1 2) (m : x ∈ cornerSupport G) :
    3 ≤ (exceptional G x).card := by
  have := loose_size h x
  have := corner_iff.mp m
  omega

theorem corner_count (h : G.IsSRGWith 99 14 1 2) :
    3 * (cornerSupport G).card ≤ 4 * (uncovered G).card := by
  have a := sum_le_sum (s := cornerSupport G) (f := fun _ => 3)
    (g := fun x => (exceptional G x).card) (fun _ m => corner_min h m)
  have w := a.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega))
  rwa [sum_const,smul_eq_mul,mul_comm,exceptional_total h] at w

theorem corner_trade (h : G.IsSRGWith 99 14 1 2) :
    12 * ((cornerSupport G).card : ℤ) + 8 * (uncovered G).card +
      156 * (prismPairs G).card + bareTriples G ≤ 133056 := by
  have a := sum_le_sum (s := cornerSupport G) (f := fun _ => 6)
    (g := fun x => (exceptional G x).card + (excess G x).card)
    (fun _ m => corner_iff.mp m)
  have w := a.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega))
  rw [sum_const,smul_eq_mul,sum_add_distrib,exceptional_total h] at w
  have b := sum_congr (s₁ := univ) rfl fun x _ => loose_size h x
  rw [sum_add_distrib,exceptional_total h] at b
  have := loose_total h
  have := double_bound h
  omega

theorem corner_limit (h : G.IsSRGWith 99 14 1 2) :
    18 * (cornerSupport G).card + 156 * (prismPairs G).card ≤ 133056 := by
  have := bare_nonneg G
  have := corner_count h
  have := corner_trade h
  omega

theorem TriangleParity.obstruction (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2)
    (n : c ≠ 0) : 27 ≤ (uncovered G).card ∧ (prismPairs G).card ≤ 848 := by
  have := (p.weight h n).1
  have := card_le_card (p.support h)
  have := corner_count h
  have := corner_limit h
  omega

end Conway99.Cells
