module

public import Conway99.QuadraticGauss
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix Complex

variable {n : ℕ}

def lat (M : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) := LinearMap.range M.mulVecLin

abbrev DQ (M : Matrix (Fin n) (Fin n) ℤ) : Type := (Fin n → ℤ) ⧸ lat M

theorem mulVec_injective_of_det {M : Matrix (Fin n) (Fin n) ℤ} (h : M.det ≠ 0) :
    Function.Injective M.mulVec := by
  intro v w hvw
  have h1 : M.adjugate *ᵥ (M *ᵥ v) = M.adjugate *ᵥ (M *ᵥ w) := by rw [hvw]
  rw [mulVec_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_mulVec, one_mulVec,
    one_mulVec] at h1
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  exact mul_left_cancel₀ h h2

theorem card_DQ {M : Matrix (Fin n) (Fin n) ℤ} (h : M.det ≠ 0) :
    Nat.card (DQ M) = M.det.natAbs := by
  have hinj : Function.Injective M.mulVecLin := mulVec_injective_of_det h
  let e : (Fin n → ℤ) ≃ₗ[ℤ] lat M := LinearEquiv.ofInjective M.mulVecLin hinj
  have h1 := Submodule.natAbs_det_equiv (lat M) e
  have h2 : ((lat M).subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ lat M)) =
      M.mulVecLin := by
    ext v i
    rfl
  rw [h2, Matrix.det_mulVecLin] at h1
  exact h1.symm

theorem finite_DQ {M : Matrix (Fin n) (Fin n) ℤ} (h : M.det ≠ 0) : Finite (DQ M) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_DQ h]
  exact Int.natAbs_ne_zero.mpr h

def toRat (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)

def ratVec (v : Fin n → ℤ) : Fin n → ℚ := fun i => v i

noncomputable def bf (Q : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℚ :=
  ratVec x ⬝ᵥ ((toRat Q)⁻¹ *ᵥ ratVec y)

def IsEvenForm (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Qᵀ = Q ∧ Q.det ≠ 0 ∧ ∀ i, (2 : ℤ) ∣ Q i i

theorem ratVec_mulVec (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    ratVec (M *ᵥ v) = toRat M *ᵥ ratVec v := by
  funext i
  simp [ratVec, toRat, Matrix.mulVec, dotProduct]

theorem toRat_det_ne {Q : Matrix (Fin n) (Fin n) ℤ} (h : Q.det ≠ 0) : (toRat Q).det ≠ 0 := by
  have h1 : (toRat Q).det = ((Q.det : ℤ) : ℚ) := by
    rw [toRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [h1]
  exact_mod_cast h

theorem inv_mul_toRat {Q : Matrix (Fin n) (Fin n) ℤ} (h : Q.det ≠ 0) :
    (toRat Q)⁻¹ * toRat Q = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (toRat_det_ne h))

theorem bf_lat_right {Q : Matrix (Fin n) (Fin n) ℤ} (h : Q.det ≠ 0) (x m : Fin n → ℤ) :
    bf Q x (Q *ᵥ m) = ((x ⬝ᵥ m : ℤ) : ℚ) := by
  rw [bf, ratVec_mulVec, mulVec_mulVec, inv_mul_toRat h, one_mulVec]
  simp [ratVec, dotProduct]

theorem bf_symm {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Qᵀ = Q) (x y : Fin n → ℤ) :
    bf Q x y = bf Q y x := by
  have hs : ((toRat Q)⁻¹)ᵀ = (toRat Q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    rw [toRat, ← Matrix.transpose_map, hQ]
  unfold bf
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem bf_add_left (Q : Matrix (Fin n) (Fin n) ℤ) (x x' y : Fin n → ℤ) :
    bf Q (x + x') y = bf Q x y + bf Q x' y := by
  unfold bf
  have : ratVec (x + x') = ratVec x + ratVec x' := by
    funext i
    simp [ratVec]
  rw [this, add_dotProduct]

theorem bf_add_right (Q : Matrix (Fin n) (Fin n) ℤ) (x y y' : Fin n → ℤ) :
    bf Q x (y + y') = bf Q x y + bf Q x y' := by
  unfold bf
  have : ratVec (y + y') = ratVec y + ratVec y' := by
    funext i
    simp [ratVec]
  rw [this, mulVec_add, dotProduct_add]

theorem even_quad {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Qᵀ = Q) (hd : ∀ i, (2 : ℤ) ∣ Q i i)
    (m : Fin n → ℤ) : (2 : ℤ) ∣ m ⬝ᵥ (Q *ᵥ m) := by
  have h1 : m ⬝ᵥ (Q *ᵥ m) = ∑ i, ∑ j, m i * Q i j * m j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ((∑ i, ∑ j, m i * Q i j * m j : ℤ) : ZMod 2) = 0 := by
    rw [← Finset.sum_product', Int.cast_sum]
    refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x _
      have hs : Q x.2 x.1 = Q x.1 x.2 := by
        have := congrFun (congrFun hQ x.1) x.2
        simpa [Matrix.transpose_apply] using this
      change ((m x.1 * Q x.1 x.2 * m x.2 : ℤ) : ZMod 2) + ((m x.2 * Q x.2 x.1 * m x.1 : ℤ) : ZMod 2) = 0
      rw [hs, show m x.2 * Q x.1 x.2 * m x.1 = m x.1 * Q x.1 x.2 * m x.2 by ring]
      exact CharTwo.add_self_eq_zero _
    · intro x _ hx hxx
      apply hx
      have h3 : x.2 = x.1 := congrArg Prod.fst hxx
      change ((m x.1 * Q x.1 x.2 * m x.2 : ℤ) : ZMod 2) = 0
      rw [h3]
      obtain ⟨k, hk⟩ := hd x.1
      rw [hk]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      ring
    · intro x _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro x _
      rfl
  rw [h1]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2

noncomputable def phi (Q : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) : ℂ := cexp (Real.pi * I * (bf Q y y : ℂ))

theorem exp_pi_I_even (k : ℤ) : cexp (Real.pi * I * ((2 * k : ℤ) : ℂ)) = 1 := by
  have := exp_int_mul_two_pi_mul_I k
  rw [← this]
  congr 1
  push_cast
  ring

theorem phi_add_lat {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q) (y m : Fin n → ℤ) :
    phi Q (y + Q *ᵥ m) = phi Q y := by
  obtain ⟨hs, hdet, hd⟩ := hQ
  obtain ⟨k, hk⟩ := even_quad hs hd m
  have h1 : bf Q (y + Q *ᵥ m) (y + Q *ᵥ m) =
      bf Q y y + ((2 * ((y ⬝ᵥ m) + k) : ℤ) : ℚ) := by
    rw [bf_add_left, bf_add_right, bf_add_right, bf_lat_right hdet, bf_symm hs (Q *ᵥ m) y,
      bf_lat_right hdet, bf_lat_right hdet, dotProduct_comm (Q *ᵥ m) m, hk]
    push_cast
    ring
  unfold phi
  rw [h1]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h2 := exp_pi_I_even ((y ⬝ᵥ m) + k)
  push_cast at h2
  rw [h2, mul_one]

section FiniteSums

open Finset

theorem sum_comp_surj {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (π : A →+ B) (hπ : Function.Surjective π) (f : B → ℂ) :
    ∑ a, f (π a) = (#{a | π a = 0} : ℂ) * ∑ b, f b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := univ) (fun a _ => mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∑ a ∈ {a | π a = b}, f (π a) = ∑ a ∈ {a | π a = b}, f b :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  congr 2
  exact AddMonoidHom.card_fiber_eq_of_mem_range π (hπ b) ⟨0, map_zero π⟩

theorem sum_eq_sum_good {F : Type*} [AddCommGroup F] [Fintype F] (H : AddSubgroup F) [Fintype H]
    (φ : F → ℂ) (β : F → H → ℂ) (hβ : ∀ x h₁ h₂, β x (h₁ + h₂) = β x h₁ * β x h₂)
    (hφ : ∀ x (h : H), φ (x + h) = φ x * β x h) [DecidablePred fun x => ∀ h, β x h = 1] :
    ∑ x, φ x = ∑ x ∈ {x | ∀ h, β x h = 1}, φ x := by
  have hS : ∀ x, ∑ h : H, β x h = if ∀ h, β x h = 1 then (Fintype.card H : ℂ) else 0 := by
    intro x
    split_ifs with hx
    · rw [Finset.sum_congr rfl fun h _ => hx h]
      simp
    · push Not at hx
      obtain ⟨h₀, hh₀⟩ := hx
      have h1 : ∑ h : H, β x h = β x h₀ * ∑ h : H, β x h := by
        rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft h₀)]
        exact Finset.sum_congr rfl fun h _ => by simp [hβ]
      have h2 : (1 - β x h₀) * ∑ h : H, β x h = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hh₀))
  have hcard : (Fintype.card H : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h3 : (Fintype.card H : ℂ) * ∑ x, φ x = ∑ x, φ x * ∑ h : H, β x h := by
    calc (Fintype.card H : ℂ) * ∑ x, φ x = ∑ _h : H, ∑ x, φ x := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ h : H, ∑ x, φ (x + h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          exact (Equiv.sum_comp (Equiv.addRight (h : F)) φ).symm
      _ = ∑ x, φ x * ∑ h : H, β x h := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => hφ x h
  have h4 : ∑ x, φ x * ∑ h : H, β x h =
      (Fintype.card H : ℂ) * ∑ x ∈ {x | ∀ h, β x h = 1}, φ x := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hS x]
    split_ifs <;> ring
  rw [h4] at h3
  exact mul_left_cancel₀ hcard h3

end FiniteSums

section Transform

variable {Q P : Matrix (Fin n) (Fin n) ℤ}

theorem toRat_mul (A B : Matrix (Fin n) (Fin n) ℤ) : toRat (A * B) = toRat A * toRat B := by
  rw [toRat, Matrix.map_mul]
  rfl

theorem toRat_transpose (A : Matrix (Fin n) (Fin n) ℤ) : toRat Aᵀ = (toRat A)ᵀ := by
  rw [toRat, Matrix.transpose_map]
  rfl

theorem isEvenForm_transform (hQ : IsEvenForm Q) (hP : P.det ≠ 0) : IsEvenForm (Pᵀ * Q * P) := by
  obtain ⟨hs, hdet, hd⟩ := hQ
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP hdet) hP
  · intro i
    have h1 := even_quad hs hd (fun j => P j i)
    have h2 : (Pᵀ * Q * P) i i = (fun j => P j i) ⬝ᵥ (Q *ᵥ fun j => P j i) := by
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h2]
    exact h1

theorem bf_transform (hQ : Q.det ≠ 0) (hP : P.det ≠ 0) (y z : Fin n → ℤ) :
    bf (Pᵀ * Q * P) (Pᵀ *ᵥ y) (Pᵀ *ᵥ z) = bf Q y z := by
  have hPr : IsUnit (toRat P).det := isUnit_iff_ne_zero.mpr (toRat_det_ne hP)
  have hQr : IsUnit (toRat Q).det := isUnit_iff_ne_zero.mpr (toRat_det_ne hQ)
  have hPtr : IsUnit (toRat P)ᵀ.det := by rwa [Matrix.det_transpose]
  have hinv : (toRat (Pᵀ * Q * P))⁻¹ = (toRat P)⁻¹ * (toRat Q)⁻¹ * ((toRat P)ᵀ)⁻¹ := by
    rw [toRat_mul, toRat_mul, toRat_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.mul_assoc]
  unfold bf
  rw [ratVec_mulVec, ratVec_mulVec, hinv, toRat_transpose, mulVec_mulVec]
  rw [Matrix.mul_assoc ((toRat P)⁻¹ * (toRat Q)⁻¹), Matrix.nonsing_inv_mul _ hPtr, Matrix.mul_one,
    mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hPr, Matrix.one_mul]

end Transform

section GaussSum

noncomputable def rep {M : Matrix (Fin n) (Fin n) ℤ} (d : DQ M) : Fin n → ℤ :=
  Classical.choose (Submodule.Quotient.mk_surjective (lat M) d)

theorem mk_rep {M : Matrix (Fin n) (Fin n) ℤ} (d : DQ M) :
    Submodule.Quotient.mk (p := lat M) (rep d) = d :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective (lat M) d)

theorem exists_of_mk_eq {M : Matrix (Fin n) (Fin n) ℤ} {x y : Fin n → ℤ}
    (h : Submodule.Quotient.mk (p := lat M) x = Submodule.Quotient.mk y) :
    ∃ m, x = y + M *ᵥ m := by
  rw [Submodule.Quotient.eq] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [← sub_eq_iff_eq_add', ← hm]; rfl⟩

noncomputable def phiQ (Q : Matrix (Fin n) (Fin n) ℤ) (d : DQ Q) : ℂ := phi Q (rep d)

theorem phiQ_mk {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q) (y : Fin n → ℤ) :
    phiQ Q (Submodule.Quotient.mk y) = phi Q y := by
  obtain ⟨m, hm⟩ := exists_of_mk_eq (M := Q) (mk_rep (Submodule.Quotient.mk (p := lat Q) y))
  unfold phiQ
  rw [hm, phi_add_lat hQ]

noncomputable def gauss (Q : Matrix (Fin n) (Fin n) ℤ) : ℂ := ∑ᶠ d : DQ Q, phiQ Q d

theorem exp_two_pi_I_int (k : ℤ) : cexp (2 * Real.pi * I * (k : ℂ)) = 1 := by
  rw [← exp_int_mul_two_pi_mul_I k]
  congr 1
  ring

theorem bf_lat_left {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q) (m y : Fin n → ℤ) :
    bf Q (Q *ᵥ m) y = ((m ⬝ᵥ y : ℤ) : ℚ) := by
  rw [bf_symm hQ.1, bf_lat_right hQ.2.1, dotProduct_comm]

theorem phi_add (Q : Matrix (Fin n) (Fin n) ℤ) (hQ : IsEvenForm Q) (x y : Fin n → ℤ) :
    phi Q (x + y) = phi Q x * phi Q y * cexp (2 * Real.pi * I * (bf Q x y : ℂ)) := by
  unfold phi
  rw [bf_add_left, bf_add_right, bf_add_right, bf_symm hQ.1 y x, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem bf_PQ {Q P : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.det ≠ 0) (hP : P.det ≠ 0)
    (v k : Fin n → ℤ) :
    bf (Pᵀ * Q * P) v (Pᵀ *ᵥ (Q *ᵥ k)) = ratVec v ⬝ᵥ ((toRat P)⁻¹ *ᵥ ratVec k) := by
  have hPr : IsUnit (toRat P).det := isUnit_iff_ne_zero.mpr (toRat_det_ne hP)
  have hQr : IsUnit (toRat Q).det := isUnit_iff_ne_zero.mpr (toRat_det_ne hQ)
  have hPtr : IsUnit (toRat P)ᵀ.det := by rwa [Matrix.det_transpose]
  have hinv : (toRat (Pᵀ * Q * P))⁻¹ = (toRat P)⁻¹ * (toRat Q)⁻¹ * ((toRat P)ᵀ)⁻¹ := by
    rw [toRat_mul, toRat_mul, toRat_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.mul_assoc]
  unfold bf
  rw [ratVec_mulVec, ratVec_mulVec, hinv, toRat_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc ((toRat P)⁻¹ * (toRat Q)⁻¹)]
  rw [Matrix.nonsing_inv_mul _ hPtr, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hQr, Matrix.mul_one]

theorem rep_mk {M : Matrix (Fin n) (Fin n) ℤ} (a : Fin n → ℤ) :
    ∃ m, rep (Submodule.Quotient.mk (p := lat M) a) = a + M *ᵥ m :=
  exists_of_mk_eq (mk_rep _)

theorem exp_bf_mk {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q) (a b : Fin n → ℤ) :
    cexp (2 * Real.pi * I * (bf Q (rep (Submodule.Quotient.mk (p := lat Q) a))
      (rep (Submodule.Quotient.mk (p := lat Q) b)) : ℂ)) =
      cexp (2 * Real.pi * I * (bf Q a b : ℂ)) := by
  obtain ⟨m₁, h₁⟩ := rep_mk (M := Q) a
  obtain ⟨m₂, h₂⟩ := rep_mk (M := Q) b
  rw [h₁, h₂, bf_add_left, bf_add_right, bf_add_right, bf_lat_right hQ.2.1, bf_lat_left hQ,
    bf_lat_left hQ]
  push_cast
  rw [show 2 * ↑Real.pi * I * (↑(bf Q a b) + ↑(a ⬝ᵥ m₂) + (↑(m₁ ⬝ᵥ b) + ↑(m₁ ⬝ᵥ (Q *ᵥ m₂)))) =
    2 * ↑Real.pi * I * ↑(bf Q a b) + 2 * ↑Real.pi * I *
      ((a ⬝ᵥ m₂ + m₁ ⬝ᵥ b + m₁ ⬝ᵥ (Q *ᵥ m₂) : ℤ) : ℂ) by push_cast; ring, Complex.exp_add,
    exp_two_pi_I_int, mul_one]

theorem int_of_exp_eq_one {r : ℚ} (h : cexp (2 * Real.pi * I * (r : ℂ)) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h3 : ((r : ℂ)) = (k : ℂ) := by
    have := hk
    rw [show (k : ℂ) * (2 * ↑Real.pi * I) = 2 * ↑Real.pi * I * k by ring] at this
    exact mul_left_cancel₀ h2 this
  exact_mod_cast h3

theorem gauss_sub {Q P : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q) (hP : P.det ≠ 0) :
    gauss (Pᵀ * Q * P) = (P.det.natAbs : ℂ) * gauss Q := by
  classical
  set Q' := Pᵀ * Q * P with hQ'def
  have hQ' : IsEvenForm Q' := isEvenForm_transform hQ hP
  have hQP : (Q * P).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hQ.2.1 hP
  have := finite_DQ hQ.2.1
  have := finite_DQ hQ'.2.1
  have := finite_DQ hQP
  let _ : Fintype (DQ Q) := Fintype.ofFinite _
  let _ : Fintype (DQ Q') := Fintype.ofFinite _
  let _ : Fintype (DQ (Q * P)) := Fintype.ofFinite _
  unfold gauss
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hι : lat (Q * P) ≤ (lat Q').comap (Pᵀ.mulVecLin) := by
    rintro _ ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    change Q' *ᵥ m = Pᵀ *ᵥ ((Q * P) *ᵥ m)
    rw [hQ'def, mulVec_mulVec, Matrix.mul_assoc]
  let ι := (lat (Q * P)).mapQ (lat Q') (Pᵀ.mulVecLin) hι
  have hι_mk : ∀ v, ι (Submodule.Quotient.mk v) = Submodule.Quotient.mk (Pᵀ *ᵥ v) :=
    fun v => rfl
  have hπ : lat (Q * P) ≤ (lat Q).comap LinearMap.id := by
    rintro _ ⟨m, rfl⟩
    refine ⟨P *ᵥ m, ?_⟩
    change Q *ᵥ (P *ᵥ m) = (Q * P) *ᵥ m
    rw [mulVec_mulVec]
  let π := (lat (Q * P)).mapQ (lat Q) LinearMap.id hπ
  have hπ_mk : ∀ v, π (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := fun v => rfl
  have hPt : (Pᵀ).det ≠ 0 := by rwa [det_transpose]
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, hι_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨m, hm⟩ := hx
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨m, ?_⟩
    apply mulVec_injective_of_det hPt
    change Pᵀ *ᵥ ((Q * P) *ᵥ m) = Pᵀ *ᵥ v
    rw [← hm]
    change Pᵀ *ᵥ ((Q * P) *ᵥ m) = Q' *ᵥ m
    rw [hQ'def, mulVec_mulVec, Matrix.mul_assoc]
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  let H : AddSubgroup (DQ Q') := ((lat (Pᵀ * Q)).map (lat Q').mkQ).toAddSubgroup
  have hH : ∀ h : H, ∃ k, (h : DQ Q') = Submodule.Quotient.mk (Pᵀ *ᵥ (Q *ᵥ k)) := by
    rintro ⟨h, hh⟩
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hh
    refine ⟨k, ?_⟩
    change Submodule.Quotient.mk ((Pᵀ * Q) *ᵥ k) = _
    rw [mulVec_mulVec]
  let β : DQ Q' → H → ℂ := fun x h => cexp (2 * Real.pi * I * (bf Q' (rep x) (rep (h : DQ Q')) : ℂ))
  have hβ : ∀ x h₁ h₂, β x (h₁ + h₂) = β x h₁ * β x h₂ := by
    intro x h₁ h₂
    simp only [β]
    have h3 : ∃ m, rep ((h₁ + h₂ : H) : DQ Q') = rep (h₁ : DQ Q') + rep (h₂ : DQ Q') + Q' *ᵥ m := by
      apply exists_of_mk_eq
      rw [mk_rep, Submodule.Quotient.mk_add, mk_rep, mk_rep]
      rfl
    obtain ⟨m, hm⟩ := h3
    rw [hm, bf_add_right, bf_add_right, bf_lat_right hQ'.2.1, ← Complex.exp_add]
    push_cast
    rw [show 2 * ↑Real.pi * I * (↑(bf Q' (rep x) (rep (h₁ : DQ Q'))) +
        ↑(bf Q' (rep x) (rep (h₂ : DQ Q'))) + ↑(rep x ⬝ᵥ m)) =
      (2 * ↑Real.pi * I * ↑(bf Q' (rep x) (rep (h₁ : DQ Q'))) +
        2 * ↑Real.pi * I * ↑(bf Q' (rep x) (rep (h₂ : DQ Q')))) +
        2 * ↑Real.pi * I * ((rep x ⬝ᵥ m : ℤ) : ℂ) by ring, Complex.exp_add,
      exp_two_pi_I_int, mul_one]
  have hphiH : ∀ h : H, phi Q' (rep (h : DQ Q')) = 1 := by
    intro h
    obtain ⟨k, hk⟩ := hH h
    rw [← phiQ, hk, phiQ_mk hQ', phi, bf_transform hQ.2.1 hP, bf_lat_right hQ.2.1]
    obtain ⟨j, hj⟩ := even_quad hQ.1 hQ.2.2 k
    rw [dotProduct_comm, hj]
    exact_mod_cast exp_pi_I_even j
  have hφ : ∀ x (h : H), phiQ Q' (x + h) = phiQ Q' x * β x h := by
    intro x h
    have h3 : ∃ m, rep (x + (h : DQ Q')) = rep x + rep (h : DQ Q') + Q' *ᵥ m := by
      apply exists_of_mk_eq
      rw [mk_rep, Submodule.Quotient.mk_add, mk_rep, mk_rep]
    obtain ⟨m, hm⟩ := h3
    unfold phiQ
    rw [hm, phi_add_lat hQ', phi_add Q' hQ', hphiH, mul_one]
  have hgood := sum_eq_sum_good H (phiQ Q') β hβ hφ
  have hfilter : (Finset.univ.filter fun x => ∀ h, β x h = 1) = Finset.univ.image ι := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      set v := rep x
      have hk : ∀ k : Fin n → ℤ, ∃ z : ℤ, ratVec v ⬝ᵥ ((toRat P)⁻¹ *ᵥ ratVec k) = z := by
        intro k
        have h4 := hx ⟨Submodule.Quotient.mk (Pᵀ *ᵥ (Q *ᵥ k)),
          ⟨(Pᵀ * Q) *ᵥ k, ⟨k, rfl⟩, by
            change Submodule.Quotient.mk ((Pᵀ * Q) *ᵥ k) = _
            rw [mulVec_mulVec]⟩⟩
        simp only [β] at h4
        rw [← mk_rep x, exp_bf_mk hQ', bf_PQ hQ.2.1 hP] at h4
        exact int_of_exp_eq_one h4
      choose w hw using fun j : Fin n => hk (Pi.single j 1)
      refine ⟨Submodule.Quotient.mk w, ?_⟩
      rw [hι_mk, ← mk_rep x]
      congr 1
      have hPr : IsUnit (toRat P).det := isUnit_iff_ne_zero.mpr (toRat_det_ne hP)
      have h5 : ratVec w = ((toRat P)⁻¹)ᵀ *ᵥ ratVec v := by
        funext j
        show ((w j : ℤ) : ℚ) = _
        rw [← hw j]
        simp only [Matrix.mulVec, dotProduct, ratVec, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Pi.single_apply, mul_comm]
      have h6 : ratVec (Pᵀ *ᵥ w) = ratVec v := by
        rw [ratVec_mulVec, h5, toRat_transpose, mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul _ hPr, Matrix.transpose_one, one_mulVec]
      funext j
      have := congrFun h6 j
      simp only [ratVec] at this
      exact_mod_cast this
    · rintro ⟨y, rfl⟩ h
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨k, hk⟩ := hH h
      simp only [β]
      rw [hk, hι_mk, exp_bf_mk hQ', bf_transform hQ.2.1 hP, bf_lat_right hQ.2.1]
      exact exp_two_pi_I_int _
  rw [hgood, hfilter, Finset.sum_image fun a _ b _ hab => hι_inj hab]
  have hcomp : ∀ y, phiQ Q' (ι y) = phiQ Q (π y) := by
    intro y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [hι_mk, hπ_mk, phiQ_mk hQ', phiQ_mk hQ, phi, phi, bf_transform hQ.2.1 hP]
  rw [Finset.sum_congr rfl fun y _ => hcomp y]
  have h7 := sum_comp_surj π.toAddMonoidHom hπ_surj (phiQ Q)
  have h8 := sum_comp_surj π.toAddMonoidHom hπ_surj (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h8
  change ∑ y, phiQ Q (π y) = _
  change ∑ y, phiQ Q (π.toAddMonoidHom y) = _
  rw [h7]
  congr 1
  have hc1 : (Fintype.card (DQ (Q * P)) : ℂ) = ((Q.det.natAbs * P.det.natAbs : ℕ) : ℂ) := by
    rw [Fintype.card_eq_nat_card, card_DQ hQP, det_mul, Int.natAbs_mul]
  have hc2 : (Fintype.card (DQ Q) : ℂ) = (Q.det.natAbs : ℂ) := by
    rw [Fintype.card_eq_nat_card, card_DQ hQ.2.1]
  rw [hc1, hc2] at h8
  have hq : (Q.det.natAbs : ℂ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hQ.2.1
  push_cast at h8
  have h9 : (Q.det.natAbs : ℂ) * P.det.natAbs = (Q.det.natAbs : ℂ) *
      (Finset.univ.filter fun a => π.toAddMonoidHom a = 0).card := by
    rw [h8]; ring
  exact (mul_left_cancel₀ hq h9).symm

end GaussSum

section Diagonal

theorem bf_diagonal (d : Fin n → ℤ) (hd : ∀ i, d i ≠ 0) (y : Fin n → ℤ) :
    bf (Matrix.diagonal d) y y = ∑ i, ((y i : ℚ) ^ 2 / d i) := by
  have h1 : toRat (Matrix.diagonal d) = Matrix.diagonal fun i => (d i : ℚ) := by
    rw [toRat, Matrix.diagonal_map (map_zero _)]
    rfl
  have hu : IsUnit fun i => (d i : ℚ) := by
    rw [Pi.isUnit_iff]
    intro i
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd i)
  have h2 : (Matrix.diagonal fun i => (d i : ℚ))⁻¹ = Matrix.diagonal fun i => ((d i : ℚ))⁻¹ := by
    rw [Matrix.inv_diagonal, Ring.inverse_of_isUnit hu]
    congr 1
    funext i
    have h3 : (hu.unit⁻¹ : (Fin n → ℚ)ˣ) * hu.unit = 1 := inv_mul_cancel _
    have h4 := congrFun (congrArg Units.val h3) i
    simp only [Units.val_mul, Pi.mul_apply, IsUnit.unit_spec, Units.val_one, Pi.one_apply] at h4
    have h5 : (d i : ℚ) ≠ 0 := by exact_mod_cast hd i
    field_simp
    exact h4
  unfold bf
  rw [h1, h2]
  simp only [dotProduct, ratVec, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (d i : ℚ) ≠ 0 := by exact_mod_cast hd i
  field_simp

theorem gauss_diagonal (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    gauss (Matrix.diagonal fun i => ((2 * m i : ℕ) : ℤ)) =
      ∏ i, ((Real.sqrt ((2 * m i : ℕ) : ℝ) : ℂ) * cexp (Real.pi * I / 4)) := by
  classical
  set d : Fin n → ℤ := fun i => ((2 * m i : ℕ) : ℤ) with hddef
  have hd : ∀ i, d i ≠ 0 := fun i => by
    simp only [hddef]
    have : 2 * m i ≠ 0 := by have := hm i; omega
    exact_mod_cast this
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hQ : IsEvenForm (Matrix.diagonal d) := by
    refine ⟨Matrix.diagonal_transpose d, hdet, fun i => ?_⟩
    rw [Matrix.diagonal_apply_eq]
    exact ⟨m i, by simp [hddef]⟩
  have := finite_DQ hdet
  let _ : Fintype (DQ (Matrix.diagonal d)) := Fintype.ofFinite _
  let f : (∀ i, Fin (2 * m i)) → DQ (Matrix.diagonal d) :=
    fun x => Submodule.Quotient.mk (fun i => ((x i : ℕ) : ℤ))
  have hf : Function.Bijective f := by
    constructor
    · intro x x' hxx
      obtain ⟨k, hk⟩ := exists_of_mk_eq hxx
      funext i
      have h1 := congrFun hk i
      simp only [Matrix.mulVec_diagonal, Pi.add_apply] at h1
      have h2 : (((x i : ℕ) : ℤ) - ((x' i : ℕ) : ℤ)) = d i * k i := by linarith
      have h3 : (x i : ℕ) < 2 * m i := (x i).2
      have h4 : (x' i : ℕ) < 2 * m i := (x' i).2
      have h5 : d i = ((2 * m i : ℕ) : ℤ) := rfl
      rw [h5] at h2
      push_cast at h2
      have h6 : k i = 0 := by
        rcases lt_trichotomy (k i) 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      rw [h6, mul_zero, sub_eq_zero] at h2
      exact Fin.ext (by exact_mod_cast h2)
    · intro z
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hpos : ∀ i, (0 : ℤ) < d i := fun i => by
        simp only [hddef]
        have : 0 < 2 * m i := by have := hm i; omega
        exact_mod_cast this
      refine ⟨fun i => ⟨(v i % d i).toNat, ?_⟩, ?_⟩
      · have h1 := Int.emod_lt_of_pos (v i) (hpos i)
        have h2 := Int.emod_nonneg (v i) (hpos i).ne'
        have h3 : (v i % d i).toNat < (d i).toNat := by omega
        have h4 : (d i).toNat = 2 * m i := by simp only [hddef]; omega
        omega
      · apply (Submodule.Quotient.eq _).mpr
        refine ⟨fun i => -(v i / d i), ?_⟩
        funext i
        change (Matrix.diagonal d *ᵥ fun i => -(v i / d i)) i = _
        rw [Matrix.mulVec_diagonal]
        simp only [Pi.sub_apply]
        have h2 := Int.emod_nonneg (v i) (hpos i).ne'
        rw [Int.toNat_of_nonneg h2]
        have := Int.mul_ediv_add_emod (v i) (d i)
        linarith
  unfold gauss
  rw [finsum_eq_sum_of_fintype, ← (Equiv.ofBijective f hf).sum_comp]
  have h1 : ∀ x : ∀ i, Fin (2 * m i), phiQ (Matrix.diagonal d) (Equiv.ofBijective f hf x) =
      ∏ i, cexp (Real.pi * I * ((x i : ℕ) : ℂ) ^ 2 / ((2 * m i : ℕ) : ℂ)) := by
    intro x
    rw [Equiv.ofBijective_apply, phiQ_mk hQ, phi, bf_diagonal d hd, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hddef]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  rw [← Fintype.prod_sum (fun i (j : Fin (2 * m i)) =>
    cexp (Real.pi * I * ((j : ℕ) : ℂ) ^ 2 / ((2 * m i : ℕ) : ℂ)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact gauss_sum_even_eq (m i) (hm i)

end Diagonal

section Diagonalize

theorem exists_int_mul (q : ℚ) : ∃ z : ℤ, (q.den : ℚ) * q = z :=
  ⟨q.num, by rw [mul_comm, Rat.mul_den_eq_num]⟩

theorem exists_diag {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Qᵀ = Q) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ, P.det ≠ 0 ∧ ∀ i j, i ≠ j → (Pᵀ * Q * P) i j = 0 := by
  classical
  set B := Matrix.toBilin' (toRat Q) with hB
  have hsymm : LinearMap.IsSymm B := by
    rw [LinearMap.isSymm_def]
    intro x y
    simp only [RingHom.id_apply]
    rw [hB, Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec,
      ← mulVec_transpose, ← toRat_transpose, hQ, dotProduct_comm]
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨v₀, hv₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hfr : Module.finrank ℚ (Fin n → ℚ) = n := Module.finrank_fin_fun ℚ
  let v := v₀.reindex (finCongr hfr)
  have hv : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    simp only [v, Module.Basis.reindex_apply]
    exact hv₀ (fun h => hij (by simpa using congrArg (finCongr hfr) h))
  let c : Fin n → ℕ := fun j => ∏ i, (v j i).den
  have hc : ∀ j, 0 < c j := fun j => Finset.prod_pos fun i _ => (v j i).den_pos
  have hint : ∀ j i, ∃ z : ℤ, (c j : ℚ) * v j i = z := by
    intro j i
    obtain ⟨z, hz⟩ := exists_int_mul (v j i)
    have hdvd : (v j i).den ∣ c j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t * z, ?_⟩
    rw [ht]
    push_cast
    rw [← hz]
    ring
  choose w hw using hint
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => w j i
  have hPr : toRat P = (Matrix.of fun i j => v j i) * Matrix.diagonal fun j => (c j : ℚ) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [toRat, P, Matrix.map_apply, Matrix.of_apply, eq_intCast]
    rw [← hw j i]
    ring
  refine ⟨P, ?_, ?_⟩
  · have h1 : (Matrix.of fun i j => v j i).det ≠ 0 := by
      have h2 := (Pi.basisFun ℚ (Fin n)).isUnit_det v
      rw [Module.Basis.det_apply] at h2
      have h3 : (Pi.basisFun ℚ (Fin n)).toMatrix v = Matrix.of fun i j => v j i := by
        ext i j
        simp [Module.Basis.toMatrix_apply]
      rw [h3] at h2
      exact h2.ne_zero
    have h4 : (toRat P).det ≠ 0 := by
      rw [hPr, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      exact_mod_cast (hc j).ne'
    intro h5
    apply h4
    have h6 : (toRat P).det = ((P.det : ℤ) : ℚ) := by
      rw [toRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h6, h5, Int.cast_zero]
  · intro i j hij
    have h1 := hv i j hij
    rw [hB, Matrix.toBilin'_apply'] at h1
    have h2 : ((Pᵀ * Q * P) i j : ℚ) = (c i : ℚ) * (c j : ℚ) * (v i ⬝ᵥ toRat Q *ᵥ v j) := by
      have h3 : ((Pᵀ * Q * P) i j : ℚ) = (toRat (Pᵀ * Q * P)) i j := by
        simp [toRat]
      rw [h3, toRat_mul, toRat_mul, toRat_transpose, hPr]
      simp only [Matrix.transpose_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.of_apply, dotProduct, Matrix.mulVec]
      simp [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h1, mul_zero] at h2
    exact_mod_cast h2

end Diagonalize

section Milgram

theorem milgram {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q)
    (hpd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) :
    0 < Q.det ∧ gauss Q = (Real.sqrt (Q.det : ℝ) : ℂ) * cexp (Real.pi * I * n / 4) := by
  classical
  obtain ⟨P, hP, hdiag⟩ := exists_diag hQ.1
  set D := Pᵀ * Q * P with hD
  have hD' : IsEvenForm D := isEvenForm_transform hQ hP
  have hcol : ∀ i, D i i = (fun j => P j i) ⬝ᵥ (Q *ᵥ fun j => P j i) := by
    intro i
    simp only [hD, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hpos : ∀ i, 0 < D i i := by
    intro i
    rw [hcol]
    refine hpd _ fun h0 => hP ?_
    exact Matrix.det_eq_zero_of_column_eq_zero i fun j => congrFun h0 j
  have hm : ∀ i, ∃ m : ℕ, 0 < m ∧ D i i = ((2 * m : ℕ) : ℤ) := by
    intro i
    obtain ⟨k, hk⟩ := hD'.2.2 i
    refine ⟨k.toNat, ?_, ?_⟩
    · have := hpos i
      omega
    · have := hpos i
      push_cast
      omega
  choose m hm0 hmD using hm
  have hDdiag : D = Matrix.diagonal fun i => ((2 * m i : ℕ) : ℤ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, hmD]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hdiag i j hij
  have hg := gauss_sub hQ hP
  rw [← hD, hDdiag, gauss_diagonal m hm0] at hg
  have hdetD : D.det = ∏ i, ((2 * m i : ℕ) : ℤ) := by
    rw [hDdiag, Matrix.det_diagonal]
  have hdetD' : D.det = P.det ^ 2 * Q.det := by
    rw [hD, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hprodpos : (0 : ℤ) < ∏ i, ((2 * m i : ℕ) : ℤ) :=
    Finset.prod_pos fun i _ => by have := hm0 i; omega
  have hQpos : 0 < Q.det := by
    have h1 : 0 < P.det ^ 2 * Q.det := by rw [← hdetD', hdetD]; exact hprodpos
    have h2 : 0 < P.det ^ 2 := by positivity
    exact pos_of_mul_pos_right h1 h2.le
  refine ⟨hQpos, ?_⟩
  have hprod : ∏ i, ((Real.sqrt ((2 * m i : ℕ) : ℝ) : ℂ) * cexp (Real.pi * I / 4)) =
      (Real.sqrt (∏ i, ((2 * m i : ℕ) : ℝ)) : ℂ) * cexp (Real.pi * I * n / 4) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_natCast_mul, Real.sqrt_prod _ (fun i _ => by positivity)]
    push_cast
    congr 1
    congr 1
    ring
  rw [hprod] at hg
  have hsq : Real.sqrt (∏ i, ((2 * m i : ℕ) : ℝ)) =
      (P.det.natAbs : ℝ) * Real.sqrt (Q.det : ℝ) := by
    have h1 : (∏ i, ((2 * m i : ℕ) : ℝ)) = ((P.det.natAbs : ℝ)) ^ 2 * (Q.det : ℝ) := by
      have h2 : ((∏ i, ((2 * m i : ℕ) : ℤ) : ℤ) : ℝ) = (((P.det ^ 2 * Q.det : ℤ)) : ℝ) := by
        rw [← hdetD, hdetD']
      calc (∏ i, ((2 * m i : ℕ) : ℝ)) = ((∏ i, ((2 * m i : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; rfl
        _ = (((P.det ^ 2 * Q.det : ℤ)) : ℝ) := h2
        _ = _ := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; push_cast; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsq] at hg
  have hP0 : (P.det.natAbs : ℂ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hP
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at hg
  apply mul_left_cancel₀ hP0
  rw [← hg]
  ring

end Milgram

end Conway99
