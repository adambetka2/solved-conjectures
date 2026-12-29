module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Matrix

lemma exists_square_det_ne_zero {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β K) :
    ∃ (f : Fin A.rank → α) (g : Fin A.rank → β), (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = A.rank := by
    rw [← A.finrank_span_range_col, ← hsp, finrank_span_eq_card hli]
  let B : Matrix α κ K := A.submatrix id a
  have hB : B.rank = A.rank := by
    have hliB : LinearIndependent K Bᵀ.row := by
      convert hli using 1
      ext i j
      rfl
    rw [← B.rank_transpose, hliB.rank_matrix, hκ]
  obtain ⟨μ, b, hb, hsp', hli'⟩ := exists_linearIndependent' K B.row
  have : Finite μ := Finite.of_injective b hb
  have : Fintype μ := Fintype.ofFinite μ
  have hμ : Fintype.card μ = A.rank := by
    rw [← hB, ← B.finrank_span_range_row, ← hsp', finrank_span_eq_card hli']
  let eμ : Fin A.rank ≃ μ := (Fintype.equivFinOfCardEq hμ).symm
  let eκ : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨b ∘ eμ, a ∘ eκ, ?_⟩
  let S : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix (b ∘ eμ) (a ∘ eκ)
  have hSrow : LinearIndependent K S.row := by
    have h1 : LinearIndependent K (B.row ∘ b ∘ eμ) := hli'.comp eμ eμ.injective
    have h2 : S.row = fun i => (B.row (b (eμ i))) ∘ eκ := by
      ext i j
      rfl
    rw [h2]
    exact LinearIndependent.of_comp (LinearEquiv.funCongrLeft K K eκ).symm.toLinearMap (by
      convert h1 using 1
      ext i j
      simp [LinearEquiv.funCongrLeft])
  have hSrank : S.rank = Fintype.card (Fin A.rank) := hSrow.rank_matrix
  have hSsurj : S.mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hSrank
  have hT : ∃ T : Matrix (Fin A.rank) (Fin A.rank) K, S * T = 1 := by
    choose cols hcols using fun j => hSsurj (Pi.single j 1)
    refine ⟨Matrix.of (fun i j => cols j i), ?_⟩
    ext i j
    have hj := congrFun (hcols j) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hj
  obtain ⟨T, hST⟩ := hT
  intro hdet
  have h1 := congrArg Matrix.det hST
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

lemma rank_eq_card_of_det_ne_zero {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n K} (hdet : S.det ≠ 0) : S.rank = Fintype.card n := by
  have hinj : Function.Injective S.mulVecLin := by
    intro x y hxy
    have hsub : S.mulVec (x - y) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      exact hxy
    have hadj := congrArg (S.adjugate *ᵥ ·) hsub
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at hadj
    have h0 : x - y = 0 := (smul_eq_zero.mp hadj).resolve_left hdet
    exact sub_eq_zero.mp h0
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

theorem rank_zmod_le_rank_rat {p : ℕ} [Fact p.Prime] {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℤ) :
    (M.map (Int.castRingHom (ZMod p))).rank ≤ (M.map (Int.castRingHom ℚ)).rank := by
  let M₂ := M.map (Int.castRingHom (ZMod p))
  let Mℚ := M.map (Int.castRingHom ℚ)
  obtain ⟨f, g, hdet₂⟩ := exists_square_det_ne_zero M₂
  generalize hr : M₂.rank = r at f g hdet₂
  have hdetZ : (M.submatrix f g).det ≠ 0 := by
    intro hz
    apply hdet₂
    have hm : M₂.submatrix f g = (Int.castRingHom (ZMod p)).mapMatrix (M.submatrix f g) := by
      ext i j; rfl
    rw [hm, ← RingHom.map_det, hz, map_zero]
  have hdetQ : (Mℚ.submatrix f g).det ≠ 0 := by
    have hm : Mℚ.submatrix f g = (Int.castRingHom ℚ).mapMatrix (M.submatrix f g) := by
      ext i j; rfl
    rw [hm, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ
  have hsub : (Mℚ.submatrix f g).rank = r := by
    rw [rank_eq_card_of_det_ne_zero hdetQ, Fintype.card_fin]
  rw [← hsub]
  exact Matrix.rank_submatrix_le Mℚ f g

end Conway99.Transport
