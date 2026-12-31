module

public import Conway99.DoubleRank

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

lemma link_load_parent (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (a : G.Adj x i) (b : G.Adj y i) (j : V) :
    (Λ x y * A) i j ≤ 1 := by
  rw [link_adj]
  obtain ⟨k,w⟩ := card_eq_one.mp (link_parent_degree h m a b)
  rw [w,sum_singleton]
  exact (adj_zero_one G k j).2

lemma link_diagonal_zero (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    Λ x y u v = 0 := by
  simp [link_apply,link_corner h q.rot.rev,q.1]

lemma link_shift_parent (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    L (Λ x y) u v ≤ 2 := by
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (link_symm x y),link_diagonal_zero h q]
  linarith only [link_load_parent h m q.2.2.1 q.2.2.2.1.symm v,
    link_load_parent h m q.2.2.2.2.2.symm q.2.2.2.2.1 u]

lemma link_shift_floor (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    -4 ≤ (L d * Λ x y).trace := by
  have t : 0 ≤ L (Λ x y) x y := by
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (link_symm x y),link_apply]
    exact add_nonneg (add_nonneg (link_adj_pos (G := G) _ _ _ _) (link_adj_pos (G := G) _ _ _ _))
      (by split <;> norm_num)
  rw [shift_pairing]
  have s := shift_symm (G := G) (link_symm (G := G) x y)
  simp only [impulse,Matrix.sub_mul,Matrix.add_mul,trace_sub,trace_add,trace_single_mul,
    one_smul,s.apply x y,s.apply u v]
  linarith only [t,link_shift_parent h q]

lemma self_shift_trace (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (L d * d).trace = 4 := by
  rw [← sign_test h (impulse_signs h q),trace_mul_comm,
    trace_impulse ((sign_proj h).map_mem _) q,self_contact h q]
  norm_num

lemma reflection_floor (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    -20 ≤ (L d * reflection G d).trace := by
  have a := link_shift_floor h q.rot.rot
  have b := link_shift_floor h q.rot
  have c := link_shift_floor h q.rot.rot.rot
  rw [impulse_rotate] at a
  rw [impulse_turn,map_neg,Matrix.neg_mul,trace_neg] at b
  rw [impulse_rotate,impulse_turn,map_neg,Matrix.neg_mul,trace_neg] at c
  rw [reflection_links h q,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,
    trace_sub,trace_sub,trace_sub,trace_add,self_shift_trace h q]
  linarith only [a,b,c,link_shift_floor h q]

lemma contact_energy_limit (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (T d * T d).trace ≤ 60 := by
  have a := impulse_shift_norm h q
  rw [reflection_norm h (impulse_signs h q)] at a
  have b := reflection_floor h q
  rw [reflection_apply,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at b
  have e : (T d * T d).trace = (L d * T d).trace := by
    nth_rw 1 [contact_apply]
    rw [(sign_proj h).map_id _ (impulse_signs h q),sign_test h (contact_signs h _)]
  linarith only [a,b,e]

theorem contact_moment_limit (h : G.IsSRGWith 99 14 1 2) :
    tr (U ∘ₗ U) ≤ 51975/2 := by
  have t : tr (T ∘ₗ T) ≤ 8316 * (60/16) := by
    apply trace_across_le h _ fun X _ _ => (contact_signs h (T X)).out
    intro x y m
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have e := contact_energy_limit h q
    rw [contact_impulse_trace h q] at e
    rw [LinearMap.comp_apply]
    linarith only [e]
  rw [(removed_moments h).1] at t
  linarith only [t]

end Conway99.Correspondence
