module

public import Conway99.PencilDimension
public import Conway99.RankSection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Module

variable (c : Corners G) (f : Basis (Fin 44) ℚ (eigenspaceF G))
  (e : Basis (Fin 54) ℚ (eigenspaceE G))

theorem forced_rank (h : G.IsSRGWith 99 14 1 2) :
    ∃ B ∈ primitivePencil c f e, B ≠ 0 ∧ B.rank ≤ 40 := by
  apply rank_forced _ (by simp) (by simp)
  have w := pencil_dimension f e h c
  have b := (edge_gap_bounds h).2.2.2
  simp only [Fintype.card_fin]
  omega

theorem primitive_rank_test
    (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ B ∈ primitivePencil c f e, B ≠ 0 → 42 ≤ B.rank) :
    finrank ℚ (squareSpace G) ≤ 270 := by
  have r := rank_avoidance (r := 41) (primitivePencil c f e) (by simp) (by simp) w
  rw [Fintype.card_fin,Fintype.card_fin] at r
  have t := pencil_dimension f e h c
  omega

theorem exclusion_suffices (u : PrimitiveExclusion) : Transport.nonexistence := by
  intro g
  obtain ⟨H,d,h⟩ := conway99Problem_iff_exists_isSRGWith.mp g
  obtain ⟨z⟩ := corners_exist H
  let a := finBasisOfFinrankEq ℚ _ (finrank_eigenspaceF h)
  let b := finBasisOfFinrankEq ℚ _ (finrank_eigenspaceE h)
  have l := primitive_rank_test z a b h (u H h z a b)
  have r := (edge_gap_bounds h).2.2.2
  omega

theorem forced_equations (h : G.IsSRGWith 99 14 1 2)
    {r : ℕ} (a : r ≤ 44) {τ : Type} [Fintype τ]
    (g : τ → MvPolynomial (Fin 44 × Fin 54) ℂ)
    (z : ∀ l, MvPolynomial.aeval (0 : Fin 44 × Fin 54 → ℂ) (g l) = 0)
    (b : (44 - r) * (54 - r) + Fintype.card τ ≤ 56) :
    ∃ B ∈ primitivePencil c f e, B ≠ 0 ∧ B.rank ≤ r ∧
      ∀ l, MvPolynomial.aeval (fun q : Fin 44 × Fin 54 => B q.1 q.2) (g l) = 0 := by
  by_contra x
  have t := rank_equations (primitivePencil c f e) (r := r)
    (by simpa) (by simp; omega) g z (by
      intro M m p q
      by_contra y
      exact x ⟨M,m,y,p,q⟩)
  rw [Fintype.card_fin,Fintype.card_fin] at t
  have w := pencil_dimension f e h c
  have l := (edge_gap_bounds h).2.2.2
  omega

end Conway99.Correspondence
