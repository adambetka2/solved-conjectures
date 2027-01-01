module

public import Conway99.PrimitiveRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

open Module

variable (c : Corners G) (f : Basis (Fin 44) ℚ (eigenspaceF G))
  (e : Basis (Fin 54) ℚ (eigenspaceE G))

theorem equations_ceiling (h : G.IsSRGWith 99 14 1 2)
    {r : ℕ} (a : r ≤ 44) {τ : Type} [Fintype τ]
    (g : τ → MvPolynomial (Fin 44 × Fin 54) ℂ)
    (z : ∀ l, MvPolynomial.aeval (0 : Fin 44 × Fin 54 → ℂ) (g l) = 0)
    (w : ∀ B ∈ primitivePencil c f e, B.rank ≤ r →
      (∀ l, MvPolynomial.aeval (fun q : Fin 44 × Fin 54 => B q.1 q.2) (g l) = 0) → B = 0) :
    finrank ℚ (squareSpace G) ≤ 231 + ((44 - r) * (54 - r) + Fintype.card τ) := by
  have t := rank_equations (primitivePencil c f e) (r := r) (by simpa) (by simp; omega) g z w
  rw [Fintype.card_fin,Fintype.card_fin] at t
  have d := pencil_dimension f e h c
  omega

theorem rank_ceiling (h : G.IsSRGWith 99 14 1 2) {r : ℕ} (a : r ≤ 44)
    (w : ∀ B ∈ primitivePencil c f e, B ≠ 0 → r < B.rank) :
    finrank ℚ (squareSpace G) ≤ 231 + (44 - r) * (54 - r) := by
  have t := equations_ceiling c f e h a (τ := Empty) (fun l => l.elim) (fun l => l.elim)
    (fun B m p _ => by
      by_contra n
      exact absurd (w B m n) (by omega))
  simpa using t

theorem middle_rank_test (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ B ∈ primitivePencil c f e, B ≠ 0 → 32 ≤ B.rank) :
    finrank ℚ (squareSpace G) ≤ 530 :=
  rank_ceiling c f e h (r := 31) (by norm_num) w

theorem lower_rank_test (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ B ∈ primitivePencil c f e, B ≠ 0 → 28 ≤ B.rank) :
    finrank ℚ (squareSpace G) ≤ 690 :=
  rank_ceiling c f e h (r := 27) (by norm_num) w

theorem forced_middle_rank (h : G.IsSRGWith 99 14 1 2)
    (m : 551 ≤ finrank ℚ (squareSpace G)) {τ : Type} [Fintype τ] (t : Fintype.card τ ≤ 20)
    (g : τ → MvPolynomial (Fin 44 × Fin 54) ℂ)
    (z : ∀ l, MvPolynomial.aeval (0 : Fin 44 × Fin 54 → ℂ) (g l) = 0) :
    ∃ B ∈ primitivePencil c f e, B ≠ 0 ∧ B.rank ≤ 31 ∧
      ∀ l, MvPolynomial.aeval (fun q : Fin 44 × Fin 54 => B q.1 q.2) (g l) = 0 := by
  by_contra x
  have s := equations_ceiling c f e h (r := 31) (by norm_num) g z (by
    intro B b p q
    by_contra y
    exact x ⟨B,b,y,p,q⟩)
  omega

end Conway99.Correspondence
