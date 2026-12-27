module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix
open scoped ComplexOrder

abbrev Eis : Type := QuadraticAlgebra ℤ (-1) (-1)

namespace Eis

def size (z : Eis) : ℤ := z.re * z.re - z.re * z.im + z.im * z.im

theorem size_nonneg (z : Eis) : 0 ≤ size z := by
  unfold size
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

theorem size_mul (z w : Eis) : size (z * w) = size z * size w := by
  simp only [size, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

theorem size_pos {z : Eis} (hz : z ≠ 0) : 0 < size z := by
  rcases lt_or_eq_of_le (size_nonneg z) with h | h
  · exact h
  · exfalso
    apply hz
    unfold size at h
    have h1 : z.re = 0 := by nlinarith [sq_nonneg (z.re - 2 * z.im), sq_nonneg z.re]
    have h2 : z.im = 0 := by nlinarith [sq_nonneg (z.im - 2 * z.re), sq_nonneg z.im]
    ext
    · exact h1
    · exact h2

instance : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_contra hcon
    push Not at hcon
    have h1 := mul_pos (size_pos hcon.1) (size_pos hcon.2)
    rw [← size_mul, h] at h1
    simp [size] at h1

instance : IsDomain Eis := NoZeroDivisors.to_isDomain Eis

theorem exists_near (u n : ℤ) (hn : 0 < n) : ∃ q : ℤ, -n ≤ 2 * (u - n * q) ∧ 2 * (u - n * q) ≤ n := by
  refine ⟨(2 * u + n) / (2 * n), ?_⟩
  have h1 := Int.emod_nonneg (2 * u + n) (show 2 * n ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * u + n) (show 0 < 2 * n by omega)
  have h3 := Int.emod_add_mul_ediv (2 * u + n) (2 * n)
  constructor <;> nlinarith

theorem exists_quotient (a b : Eis) (hb : b ≠ 0) : ∃ q : Eis, size (a - b * q) < size b := by
  have hn := size_pos hb
  set w : Eis := a * ⟨b.re - b.im, -b.im⟩ with hw
  obtain ⟨x, hx1, hx2⟩ := exists_near w.re (size b) hn
  obtain ⟨y, hy1, hy2⟩ := exists_near w.im (size b) hn
  refine ⟨⟨x, y⟩, ?_⟩
  set r := w.re - size b * x with hr
  set s := w.im - size b * y with hs
  have hsz : size (⟨b.re - b.im, -b.im⟩ : Eis) = size b := by
    simp only [size]
    ring
  have h1 : (a - b * ⟨x, y⟩) * ⟨b.re - b.im, -b.im⟩ = (⟨r, s⟩ : Eis) := by
    ext
    · simp only [hr, hw, size, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
      ring
    · simp only [hs, hw, size, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
      ring
  have h2 : size (a - b * ⟨x, y⟩) * size b = r * r - r * s + s * s := by
    rw [← hsz, ← size_mul, h1]
    rfl
  have h3 : 4 * (r * r - r * s + s * s) ≤ 3 * (size b * size b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2),
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1),
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2),
      mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2),
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy2),
      mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy1)]
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_right hcon hn.le, mul_pos hn hn]

noncomputable instance : EuclideanDomain Eis :=
  { (inferInstance : CommRing Eis), (inferInstance : Nontrivial Eis) with
    quotient := fun a b => by
      classical exact if hb : b = 0 then 0 else Classical.choose (exists_quotient a b hb)
    remainder := fun a b => by
      classical exact a - b * (if hb : b = 0 then 0 else Classical.choose (exists_quotient a b hb))
    quotient_zero := fun a => by simp
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun a b => (size a).toNat < (size b).toNat
    r_wellFounded := (measure fun a : Eis => (size a).toNat).wf
    remainder_lt := fun a b hb => by
      have h := Classical.choose_spec (exists_quotient a b hb)
      have h0 := size_pos hb
      simp only [hb, ↓reduceDIte]
      omega
    mul_left_not_lt := fun a b hb => by
      have h1 := size_pos hb
      have h2 := size_nonneg a
      have h3 : size a ≤ size (a * b) := by
        rw [size_mul]
        nlinarith
      omega }

instance : IsPrincipalIdealRing Eis := inferInstance

noncomputable def root : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

noncomputable def toComplex : Eis →+* ℂ where
  toFun z := z.re + z.im * root
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' z w := by
    have h : root * root = -1 - root := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      apply Complex.ext
      · simp [root]
        nlinarith
      · simp [root]
        ring
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-(z.im : ℂ) * w.im) * h

theorem toComplex_star (z : Eis) : toComplex (star z) = star (toComplex z) := by
  apply Complex.ext
  · simp [toComplex, root]
    ring
  · simp [toComplex, root]

def toThree : Eis →+* ZMod 3 where
  toFun z := z.re + z.im
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' z w := by
    have h : (3 : ZMod 3) = 0 := rfl
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-(z.im : ZMod 3) * w.im) * h

theorem toThree_star (z : Eis) : toThree (star z) = toThree z := by
  have h : (3 : ZMod 3) = 0 := rfl
  simp only [toThree, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star]
  push_cast
  linear_combination (-(z.im : ZMod 3)) * h

theorem exists_int_of_gram {ι : Type*} [Fintype ι] {r : ℕ} (B : Matrix ι (Fin r) Eis) :
    ∃ d : ℤ, 0 ≤ d ∧ (Bᴴ * B).det = (d : Eis) := by
  have hstar : star (Bᴴ * B).det = (Bᴴ * B).det := by
    rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set z := (Bᴴ * B).det with hz
  have him : z.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hstar
    simp only [QuadraticAlgebra.im_star] at h
    omega
  have hzre : z = ((z.re : ℤ) : Eis) := by
    ext
    · simp
    · simp [him]
  refine ⟨z.re, ?_, hzre⟩
  have h1 : toComplex z = ((B.map toComplex)ᴴ * B.map toComplex).det := by
    rw [hz, RingHom.map_det]
    congr 1
    rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply, toComplex_star]
  have h2 : 0 ≤ toComplex z := by
    rw [h1]
    exact (Matrix.posSemidef_conjTranspose_mul_self (B.map toComplex)).det_nonneg
  rw [hzre] at h2
  rw [map_intCast] at h2
  exact_mod_cast h2

end Eis

end Conway99
