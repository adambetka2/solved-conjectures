module

public import Conway99.LatticeDescent
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

variable {n : ℕ}

theorem SevenForm.natAbs_det {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R) :
    Q.det.natAbs = 7 ^ (n - (Q.map (Int.castRingHom (ZMod 7))).rank) := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set f := Int.castRingHom (ZMod 7)
  set Qb := Q.map f
  set Rb := R.map f
  have hcast : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ),
      castVec (M *ᵥ y) = M.map f *ᵥ castVec y := by
    intro M y
    funext i
    simp only [castVec]
    rw [show ((M *ᵥ y) i : ZMod 7) = f ((M *ᵥ y) i) from rfl, RingHom.map_mulVec]
    rfl
  have hdvd : ∀ y : Fin n → ℤ, castVec y = 0 → ∃ w, y = (7 : ℤ) • w := by
    intro y hy
    have h7 : ∀ i, (7 : ℤ) ∣ y i := by
      intro i
      have := congrFun hy i
      simp only [castVec, Pi.zero_apply] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp this
    choose w hw using h7
    exact ⟨w, funext fun i => by rw [hw i]; simp⟩
  have hRQ := h.R_mul
  have hker : LinearMap.ker Qb.mulVecLin = LinearMap.range Rb.mulVecLin := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hz
      set z' : Fin n → ℤ := fun i => ((z i).val : ℤ)
      have hz' : castVec z' = z := by funext i; simp [castVec, z']
      have h1 : castVec (Q *ᵥ z') = 0 := by rw [hcast, hz', hz]
      obtain ⟨w, hw⟩ := hdvd _ h1
      have h2 : (7 : ℤ) • z' = (7 : ℤ) • (R *ᵥ w) := by
        have := congrArg (fun v => R *ᵥ v) hw
        simp only [mulVec_mulVec, hRQ, smul_mulVec, one_mulVec, mulVec_smul] at this
        exact this
      have h3 : z' = R *ᵥ w := smul_right_injective _ (by norm_num : (7 : ℤ) ≠ 0) h2
      refine ⟨castVec w, ?_⟩
      rw [← hcast, ← h3, hz']
    · rintro ⟨y, rfl⟩
      have h7 : ((7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map f = 0 := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.zero_apply]
        split_ifs
        · simp only [mul_one, map_ofNat, f]
          rfl
        · simp
      rw [mulVec_mulVec, ← Matrix.map_mul, h.mul, h7, zero_mulVec]
  set cv : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod 7) :=
    ((Int.castAddHom (ZMod 7)).compLeft (Fin n)).toIntLinearMap
  set φ := (Rb.mulVecLin.restrictScalars ℤ).comp cv
  have hφ : ∀ y, φ y = castVec (R *ᵥ y) := fun y => by rw [hcast]; rfl
  have hkerφ : LinearMap.ker φ = lat Q := by
    ext y
    rw [LinearMap.mem_ker, hφ]
    constructor
    · intro hy
      obtain ⟨w, hw⟩ := hdvd _ hy
      refine ⟨w, ?_⟩
      change Q *ᵥ w = y
      have h1 : Q *ᵥ (R *ᵥ y) = (7 : ℤ) • y := by
        rw [mulVec_mulVec, h.mul, smul_mulVec, one_mulVec]
      rw [hw, mulVec_smul] at h1
      exact smul_right_injective _ (by norm_num : (7 : ℤ) ≠ 0) h1
    · rintro ⟨m, rfl⟩
      change castVec (R *ᵥ (Q *ᵥ m)) = 0
      rw [mulVec_mulVec, hRQ, smul_mulVec, one_mulVec]
      funext i
      simp only [castVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      push_cast
      rw [show (7 : ZMod 7) = 0 from rfl, zero_mul]
  have hrange : (LinearMap.range φ : Set (Fin n → ZMod 7)) = LinearMap.range Rb.mulVecLin := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨cv y, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => ((x i).val : ℤ), ?_⟩
      change Rb.mulVecLin (cv _) = _
      congr 1
      funext i
      simp [cv]
  have hcard : Nat.card (DQ Q) = Nat.card (LinearMap.range Rb.mulVecLin) := by
    have e1 := (Submodule.quotEquivOfEq _ _ hkerφ.symm).trans φ.quotKerEquivRange
    rw [Nat.card_congr e1.toEquiv]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simpa using Set.ext_iff.mp hrange x)
  have hrank : Rb.rank + Qb.rank = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Qb.mulVecLin
    rw [hker, Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin,
      Matrix.finrank_range_mulVecLin] at h1
    omega
  rw [← card_DQ h.det_ne, hcard, Module.natCard_eq_pow_finrank (K := ZMod 7), Nat.card_zmod]
  rw [Matrix.finrank_range_mulVecLin]
  congr 1
  omega

end Conway99
