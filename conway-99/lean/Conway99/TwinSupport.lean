module

public import Conway99.TwinCycles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix ℚ

theorem twin_odd (d : ∀ i, #(G.neighborFinset i) = 2)
    (o : Odd (Fintype.card V)) : ∃ x, twinFree G x := by
  classical
  by_contra! h
  unfold twinFree at h
  push Not at h
  choose v e n using h
  obtain ⟨f,g,r⟩ := twin_perms d
  let z (x i : V) := v i x
  let t (x : V) := if WellOrderingRel (z x) (-z x) then (1:ℕ) else 0
  have b (x : V) : z (f x) = -z (g x) := by
    funext j
    have q := congrFun (e j) x
    rw [twin_sum d r,Pi.zero_apply] at q
    exact eq_neg_of_add_eq_zero_left q
  have a (x : V) : t (f x) + t (g x) = 1 := by
    unfold t
    rw [b,neg_neg]
    rcases trichotomous_of WellOrderingRel (z (g x)) (-z (g x)) with l | l | l
    · simp [l,asymm l]
    · have u := congrFun l (g x)
      change v (g x) (g x) = -v (g x) (g x) at u
      exact False.elim (n (g x) (by linarith))
    simp [l,asymm l]
  have s := sum_congr (s₁ := univ) rfl (fun x _ => a x)
  rw [sum_add_distrib,Equiv.sum_comp,Equiv.sum_comp,sum_const,card_univ,smul_eq_mul,mul_one] at s
  obtain ⟨k,w⟩ := o
  omega

theorem twin_block (d : ∀ i, #(G.neighborFinset i) = 2)
    (o : Odd (Fintype.card V)) :
    ∃ (t : V → ℚ) (Y : Matrix V V ℚ), 0 < ∑ x, t x ∧ Y.IsSymm ∧ A * Y = diagonal t := by
  classical
  let t (x : V) : ℚ := if twinFree G x then 1 else 0
  have pos : 0 < ∑ x, t x := by
    obtain ⟨x,p⟩ := twin_odd d o
    exact sum_pos' (fun y _ => by unfold t; split <;> norm_num)
      ⟨x,mem_univ _,by simp [t,p]⟩
  have c : diagonal t * A = A * diagonal t := by
    ext x y
    rw [diagonal_mul,mul_diagonal]
    by_cases b : G.Adj x y
    · have e : twinFree G x ↔ twinFree G y := ⟨twin_stable d b,twin_stable d b.symm⟩
      simp [t,e,_root_.SimpleGraph.adjMatrix_apply,b]
    simp [_root_.SimpleGraph.adjMatrix_apply,b]
  have i : diagonal t * diagonal t = diagonal t := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    unfold t
    split <;> norm_num
  have k (v : V → ℚ) (z : A *ᵥ v = 0) : diagonal t *ᵥ v = 0 := by
    ext x
    by_cases m : twinFree G x
    · simp [mulVec,dotProduct,diagonal_apply,t,m,m v z]
    simp [mulVec,dotProduct,diagonal_apply,t,m]
  obtain ⟨Y,b,e⟩ := twin_inverse (G.isSymm_adjMatrix) (by simp [Matrix.IsSymm]) c i k
  exact ⟨t,Y,pos,b,e⟩

end Conway99.Correspondence
