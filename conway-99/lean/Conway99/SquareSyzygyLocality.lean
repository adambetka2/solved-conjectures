module

public import Conway99.SquareSyzygyRecovery

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

lemma squareSyzygy_kill_side (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (k : ∀ a, G.Adj x a → (X * (A)) a x = 0)
    (e : G.Adj x a) (m : y ∈ across G x) : X a y = 0 := by
  obtain ⟨b,f,d⟩ := triangle h e
  have t := squareSyzygy_local_row h p s e f d
  by_cases r : G.Adj b y
  · rw [squareSyzygy_local_side h p s e f d m r,k a e] at t
    linarith
  apply squareSyzygy_local_zero h p.1 s e m
  rw [mate_eq h e f d]
  exact fun g => r g.symm

lemma squareSyzygy_kill_exterior (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (k : ∀ a, G.Adj x a → (X * (A)) a x = 0)
    (m : y ∈ across G x) (j : V) : X y j = 0 := by
  have u : Opposed G X := p.1
  have l (i : V) (n : i ≠ x) : X y i = 0 := by
    by_cases e : G.Adj x i
    · rw [u.symm.apply i y]
      exact squareSyzygy_kill_side h p s k e m
    exact s m (mem_across.mpr ⟨n.symm,e⟩)
  by_cases t : j = x
  · have a := squareSyzygy_mixed_total h p y
    rw [sum_eq_single x (fun i _ n => l i n) (by simp)] at a
    rwa [t]
  exact l j t

theorem squareSyzygy_local_recovery (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (k : ∀ a, G.Adj x a → (X * (A)) a x = 0) : X = 0 := by
  have u : Opposed G X := p.1
  have z : X ∈ zeroColumn G x := by
    refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
    funext y
    exact squareSyzygy_kill_exterior h p s k y.2 x
  ext i j
  rw [Matrix.zero_apply]
  by_cases y : i ∈ across G x
  · exact squareSyzygy_kill_exterior h p s k y j
  by_cases v : j ∈ across G x
  · rw [u.symm.apply j i]
    exact squareSyzygy_kill_exterior h p s k v i
  simp only [mem_across,not_and,not_not] at y v
  by_cases l : i = x
  · subst i
    by_cases w : j = x
    · rw [w,u.diag]
    exact u.edge (v (Ne.symm w))
  by_cases w : j = x
  · rw [w,u.edge (y (Ne.symm l)).symm]
  exact column_block h z (y (Ne.symm l)) (v (Ne.symm w))

theorem squareSyzygy_local_test (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X) :
    X = 0 ↔ ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → (X * (A)) a b = 0 := by
  constructor
  · rintro rfl a b _ _ _
    rw [Matrix.zero_mul,Matrix.zero_apply]
  intro k
  apply squareSyzygy_local_recovery h p s
  intro a e
  obtain ⟨b,f,d⟩ := triangle h e
  rw [squareSyzygy_local_row h p s e f d,k a b e f d,neg_zero]

end Conway99.Correspondence
