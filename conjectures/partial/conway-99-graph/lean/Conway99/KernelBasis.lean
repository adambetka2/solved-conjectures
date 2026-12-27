module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype ι]

theorem exists_kernel_retraction (f : (ι → R) →ₗ[R] (ι → R)) :
    ∃ p : (ι → R) →ₗ[R] (ι → R), (∀ x, f (p x) = 0) ∧ ∀ x, f x = 0 → p x = x := by
  have hfin : Module.Finite R (LinearMap.range f) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hs' : ∀ y, f (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  refine ⟨LinearMap.id - s ∘ₗ f.rangeRestrict, fun x => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hs']
    exact sub_self _
  · have h0 : f.rangeRestrict x = 0 := Subtype.ext hx
    simp [h0]

variable [DecidableEq ι]

theorem exists_kernel_basis (N : Matrix ι ι R) (c : R) (hN : N * N = c • N) :
    ∃ (r : ℕ) (B : Matrix ι (Fin r) R) (X C : Matrix (Fin r) ι R),
      C * B = 1 ∧ N = B * X ∧ X * B = c • (1 : Matrix (Fin r) (Fin r) R) ∧
      N * B = c • B ∧ N.trace = c * r ∧
      ∀ {m : ℕ} (Y : Matrix ι (Fin m) R), N * Y = c • Y → B * (C * Y) = Y := by
  set f : (ι → R) →ₗ[R] (ι → R) := (N - c • (1 : Matrix ι ι R)).mulVecLin with hf
  have hfx : ∀ x, f x = N *ᵥ x - c • x := by
    intro x
    simp [hf]
  obtain ⟨p, hp0, hp1⟩ := exists_kernel_retraction f
  let b := Module.finBasis R (LinearMap.ker f)
  let q : (ι → R) →ₗ[R] LinearMap.ker f := p.codRestrict _ fun x => hp0 x
  let B : Matrix ι (Fin (Module.finrank R (LinearMap.ker f))) R := fun i j => (b j).1 i
  let C : Matrix (Fin (Module.finrank R (LinearMap.ker f))) ι R :=
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ q)
  have hC : ∀ x, C *ᵥ x = b.equivFun (q x) := by
    intro x
    rw [← Matrix.mulVecLin_apply]
    simp [C]
  have hB : ∀ y, B *ᵥ y = (b.equivFun.symm y).1 := by
    intro y
    ext i
    simp [B, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
  have hBC : ∀ x, f x = 0 → B *ᵥ (C *ᵥ x) = x := by
    intro x hx
    rw [hC, hB, LinearEquiv.symm_apply_apply]
    exact hp1 x hx
  have hfB : ∀ y, f (B *ᵥ y) = 0 := by
    intro y
    rw [hB]
    exact (b.equivFun.symm y).2
  have hCB : C * B = 1 := by
    apply Matrix.mulVec_injective
    ext1 y
    rw [← Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]
    have h : q (B *ᵥ y) = b.equivFun.symm y := Subtype.ext ((hp1 _ (hfB y)).trans (hB y))
    rw [h, LinearEquiv.apply_symm_apply]
  have hNB : N * B = c • B := by
    apply Matrix.mulVec_injective
    ext1 y
    have h := hfB y
    rw [hfx, sub_eq_zero] at h
    rw [← Matrix.mulVec_mulVec, h, Matrix.smul_mulVec]
  have hspan : ∀ {m : ℕ} (Y : Matrix ι (Fin m) R), N * Y = c • Y → B * (C * Y) = Y := by
    intro m Y hY
    apply Matrix.mulVec_injective
    ext1 y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    apply hBC
    rw [hfx, Matrix.mulVec_mulVec, hY, Matrix.smul_mulVec, sub_self]
  have hNX : N = B * (C * N) := by
    symm
    apply Matrix.mulVec_injective
    ext1 y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    apply hBC
    rw [hfx, Matrix.mulVec_mulVec, hN, Matrix.smul_mulVec, sub_self]
  have hXB : C * N * B = c • (1 : Matrix _ _ R) := by
    rw [Matrix.mul_assoc, hNB, Matrix.mul_smul, hCB]
  refine ⟨_, B, C * N, C, hCB, hNX, hXB, hNB, ?_, hspan⟩
  conv_lhs => rw [hNX]
  rw [Matrix.trace_mul_comm, hXB, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem exists_gram_cofactor [StarRing R] {r : ℕ} (N D E : Matrix ι ι R) (c s : R)
    (hND : Nᴴ * D = D * N) (hED : E * D = s • (1 : Matrix ι ι R)) (B : Matrix ι (Fin r) R)
    (X C : Matrix (Fin r) ι R) (hCB : C * B = 1) (hNX : N = B * X)
    (hXB : X * B = c • (1 : Matrix (Fin r) (Fin r) R)) :
    ∃ K : Matrix (Fin r) (Fin r) R, K * (Bᴴ * D * B) = (s * c) • (1 : Matrix _ _ R) := by
  have h1 : s • X = C * E * Xᴴ * (Bᴴ * D) := by
    calc s • X = C * (E * D) * (B * X) := by
          rw [hED, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc, hCB,
            Matrix.one_mul]
      _ = C * E * (D * N) := by rw [hNX]; simp only [Matrix.mul_assoc]
      _ = C * E * Xᴴ * (Bᴴ * D) := by
          rw [← hND, hNX, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  refine ⟨C * E * Xᴴ, ?_⟩
  rw [← Matrix.mul_assoc, ← h1, Matrix.smul_mul, hXB, smul_smul]

end Conway99
