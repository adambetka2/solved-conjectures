module

public import Conway99.DistantOverlap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
open Diagonal
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G
local notation "N" => G.neighborFinset
local notation "X₁" => advances G y x
local notation "X₂" => advances G x y
local notation "ω" => distantWeight G
local notation "R" => contactDefect G
local notation "Ω" => jointWeight G

def closeEntries (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) :
    Matrix V V ℚ :=
  Matrix.of fun a b => if b ∈ across G a then 0 else X a b

lemma close_symmetry (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (s : X.IsSymm) :
    (closeEntries G X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,closeEntries,Matrix.of_apply,s.apply i j,mem_across,
    ne_comm (a := j),G.adj_comm j i]

lemma close_entries_floor (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    112 ≤ (closeEntries G (R d) * closeEntries G (R d)).trace := by
  have s := impulse_symm x y u v
  have z := contact_signs h d
  apply close_floor h q (close_symmetry G (defect_symm h s))
  · intro i
    simp only [closeEntries,Matrix.of_apply,mem_across,ne_eq,not_true_eq_false,false_and,
      ↓reduceIte,contact_defect_apply,Matrix.sub_apply,z.shift_diag,Matrix.add_apply,symmetric_load s,
      loads_ones,zero_sub]
  intro i j e
  have n : j ∉ across G i := fun m => (mem_across.mp m).2 e
  rw [closeEntries,Matrix.of_apply,ite_eq_right n,contact_defect_apply,Matrix.sub_apply,
    z.shift_edge h e,Matrix.add_apply,symmetric_load s,loads_ones,zero_sub]

theorem distant_projection (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (P (R d) * P (R d)).trace + 218 ≤ (R d * R d).trace := by
  have p : Opposed G (P (R d)) := (sign_proj h).map_mem _
  have s := defect_symm h (impulse_symm x y u v)
  have f (i j : V) :
      (closeEntries G (R d) i j)^2 + equalWeight G (Ω x y u v) i j ≤ ((R d - P (R d)) i j)^2 := by
    rw [closeEntries,Matrix.of_apply]
    by_cases m : j ∈ across G i
    · rw [ite_eq_left m,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact equal_bound h q m
    rw [ite_eq_right m,equal_out h m,add_zero,Matrix.sub_apply,p.out m,sub_zero]
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => f i j
  simp only [sum_add_distrib,← trace_squares,(close_symmetry G s).eq,(s.sub p.symm).eq] at t
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
    trace_mul_comm (P (R d)) (R d),sign_test h p] at t
  linarith only [t,close_entries_floor h q,distant_mass h q,sign_test h p (R d)]

theorem distant_loss (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    693/2 ≤ fourthLoss G d := by
  rw [fourthLoss]
  linarith only [distant_projection h q,reflected_overlap h q]

theorem distant_rank (h : G.IsSRGWith 99 14 1 2) :
    538 ≤ Module.finrank ℚ (LinearMap.range U) := by
  have t := quartic_rank_test h 84 (693/2) (by norm_num) (fun _ _ _ _ => distant_loss h)
  by_contra! e
  have v : (Module.finrank ℚ (LinearMap.range U) : ℚ) ≤ 537 := by
    exact_mod_cast Nat.le_of_lt_succ e
  linarith only [t,v]

theorem distant_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) ≤ 848 + Module.finrank ℚ (silent G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 859 := by
  have t := rank_comparison h
  have r := distant_rank h
  have b := boundary_kernel h
  have k := turned_kernel h
  unfold silent at t ⊢
  omega

end Conway99.Correspondence
