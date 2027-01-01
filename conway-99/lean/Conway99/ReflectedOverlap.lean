module

public import Conway99.LinkImpulse

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "N" => G.neighborFinset
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G

lemma reflection_turn (x y u v : V) :
    reflection G (impulse u v y x) = -reflection G (impulse x y u v) := by
  rw [impulse_turn,map_neg]

lemma reflection_rotate (x y u v : V) :
    reflection G (impulse y x v u) = reflection G (impulse x y u v) := by
  rw [impulse_rotate]

lemma overlap_neg_right (X Y : Matrix V V ℚ) : overlap G X (-Y) = -overlap G X Y := by
  simp only [overlap,Matrix.mul_neg,Matrix.neg_mul,trace_neg]

lemma overlap_neg (X Y : Matrix V V ℚ) : overlap G (-X) Y = -overlap G X Y := by
  simp only [overlap,Matrix.neg_mul,trace_neg]

lemma link_reflection (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    overlap G (Λ x y) (reflection G (impulse x y u v)) ≤ 104 := by
  have t := link_adjacent h q.rev
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  rw [reflection_links h q,overlap_sub_right,overlap_sub_right,overlap_sub_right,
    overlap_add_right,overlap_symm (link_symm x y) (impulse_symm _ _ _ _)]
  linarith only [link_self h m,link_opposite h m,link_adjacent h q,t,link_impulse h q]

lemma reflected_impulse (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    16 ≤ overlap G (impulse x y u v) (reflection G (impulse x y u v)) := by
  have a := link_impulse h q.rot.rot
  have b := link_impulse h q.rot
  have c := link_impulse h q.rot.rot.rot
  rw [impulse_rotate] at a
  rw [impulse_turn,overlap_neg] at b
  rw [impulse_rotate,impulse_turn,overlap_neg] at c
  rw [reflection_links h q,overlap_sub_right,overlap_sub_right,overlap_sub_right,
    overlap_add_right,impulse_overlap h q]
  linarith only [a,b,c,link_impulse h q]

theorem reflected_overlap (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    overlap G (reflection G (impulse x y u v)) (reflection G (impulse x y u v)) ≤ 400 := by
  have a := link_reflection h q.rot.rot
  have b := link_reflection h q.rot
  have c := link_reflection h q.rot.rot.rot
  rw [reflection_rotate] at a
  rw [reflection_turn,overlap_neg_right] at b
  rw [reflection_rotate,reflection_turn,overlap_neg_right] at c
  conv_lhs => arg 2; rw [reflection_links h q]
  rw [overlap_sub,overlap_sub,overlap_sub,overlap_add]
  linarith only [a,b,c,link_reflection h q,reflected_impulse h q]

theorem contact_loss (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    481/2 ≤ fourthLoss G (impulse x y u v) := by
  linarith only [reflected_overlap h q,fourth_loss_floor h q]

local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "U" => reduced G

theorem fourth_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤ 49 * tr (U ∘ₗ U) - 999999/8 := by
  have t := fourth_trace_of_loss h (481/2) (fun _ _ _ _ => contact_loss h)
  linarith

theorem fourth_rank (h : G.IsSRGWith 99 14 1 2) :
    508 ≤ Module.finrank ℚ (LinearMap.range U) := by
  have t := rank_of_overlap h 88 400 (by norm_num) (fun _ _ _ _ => reflected_overlap h)
  by_contra! e
  have v : (Module.finrank ℚ (LinearMap.range U) : ℚ) ≤ 507 := by
    exact_mod_cast Nat.le_of_lt_succ e
  linarith only [t,v]

theorem rank_comparison (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (LinearMap.range U) =
      1386 + Module.finrank ℚ (silent G) := by
  have p := balanced_partition h
  have b := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at b
  unfold silent
  unfold outputs at p
  omega

theorem fourth_bounds (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) ≤ 878 + Module.finrank ℚ (silent G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 890 ∧ Module.finrank ℚ (squareSpace G) ≤ 1121 := by
  have t := rank_comparison h
  have r := fourth_rank h
  have b := boundary_kernel h
  have k := surplus_kernel h
  have l := square_lower h
  unfold silent at l t ⊢
  omega

end Conway99.Correspondence
