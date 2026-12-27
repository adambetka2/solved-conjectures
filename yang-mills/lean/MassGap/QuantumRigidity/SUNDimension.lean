module

public import MassGap.QuantumRigidity.SUNLie
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Matrix
open scoped Matrix BigOperators
namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

def starLinear (N : ℕ) : Mat N →ₗ[ℝ] Mat N where
  toFun A := Aᴴ
  map_add' A B := Matrix.conjTranspose_add A B
  map_smul' c A := by
    rw [Matrix.conjTranspose_smul]
    simp

abbrev hermSpace (N : ℕ) : Submodule ℝ (Mat N) := (starLinear N - LinearMap.id).ker
abbrev skewSpace (N : ℕ) : Submodule ℝ (Mat N) := (starLinear N + LinearMap.id).ker

theorem mem_hermSpace (A : Mat N) : A ∈ hermSpace N ↔ Aᴴ = A := by
  change Aᴴ - A = 0 ↔ _
  exact sub_eq_zero

theorem mem_skewSpace (A : Mat N) : A ∈ skewSpace N ↔ Aᴴ = -A := by
  change Aᴴ + A = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

def hermPart (A : Mat N) : hermSpace N :=
  ⟨(1/2:ℝ) • (A+Aᴴ), (mem_hermSpace _).2 (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    simp only [star_trivial, add_comm Aᴴ A])⟩

def skewPart (A : Mat N) : skewSpace N :=
  ⟨(1/2:ℝ) • (A-Aᴴ), (mem_skewSpace _).2 (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      star_trivial, ← neg_sub, smul_neg])⟩

/-- Hermitian and skew-Hermitian parts give the actual real-linear
decomposition of the complex matrix vector space. -/
def hermSkewEquiv (N : ℕ) : Mat N ≃ₗ[ℝ] (hermSpace N × skewSpace N) where
  toFun A := (hermPart A, skewPart A)
  invFun x := x.1.val + x.2.val
  left_inv A := by
    change (1/2:ℝ) • (A+Aᴴ) + (1/2:ℝ) • (A-Aᴴ) = A
    module
  right_inv x := by
    have hh := (mem_hermSpace x.1.val).1 x.1.property
    have hs := (mem_skewSpace x.2.val).1 x.2.property
    apply Prod.ext
    · apply Subtype.ext
      change (1/2:ℝ) • (x.1.val+x.2.val+(x.1.val+x.2.val)ᴴ) = x.1.val
      rw [Matrix.conjTranspose_add, hh, hs]
      module
    · apply Subtype.ext
      change (1/2:ℝ) • (x.1.val+x.2.val-(x.1.val+x.2.val)ᴴ) = x.2.val
      rw [Matrix.conjTranspose_add, hh, hs]
      module
  map_add' X Y := by
    apply Prod.ext
    · apply Subtype.ext
      change (1/2:ℝ) • (X+Y+(X+Y)ᴴ) = (1/2:ℝ) • (X+Xᴴ)+(1/2:ℝ) • (Y+Yᴴ)
      rw [Matrix.conjTranspose_add]
      module
    · apply Subtype.ext
      change (1/2:ℝ) • (X+Y-(X+Y)ᴴ) = (1/2:ℝ) • (X-Xᴴ)+(1/2:ℝ) • (Y-Yᴴ)
      rw [Matrix.conjTranspose_add]
      module
  map_smul' c X := by
    apply Prod.ext
    · apply Subtype.ext
      change (1/2:ℝ) • (c • X+(c • X)ᴴ) = c • ((1/2:ℝ) • (X+Xᴴ))
      rw [Matrix.conjTranspose_smul, star_trivial]
      module
    · apply Subtype.ext
      change (1/2:ℝ) • (c • X-(c • X)ᴴ) = c • ((1/2:ℝ) • (X-Xᴴ))
      rw [Matrix.conjTranspose_smul, star_trivial]
      module

/-- Multiplication by i identifies the real Hermitian and skew-Hermitian
matrix spaces. -/
def hermToSkew (N : ℕ) : hermSpace N ≃ₗ[ℝ] skewSpace N where
  toFun A := ⟨Complex.I • A.val, (mem_skewSpace _).2 (by
    rw [Matrix.conjTranspose_smul, (mem_hermSpace _).1 A.property,
      Complex.star_def, Complex.conj_I, neg_smul])⟩
  invFun A := ⟨(-Complex.I) • A.val, (mem_hermSpace _).2 (by
    rw [Matrix.conjTranspose_smul, (mem_skewSpace _).1 A.property,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_neg, neg_smul])⟩
  left_inv A := by
    apply Subtype.ext
    change (-Complex.I) • (Complex.I • A.val) = A.val
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  right_inv A := by
    apply Subtype.ext
    change Complex.I • ((-Complex.I) • A.val) = A.val
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  map_add' A B := by
    apply Subtype.ext
    exact smul_add _ _ _
  map_smul' c A := by
    apply Subtype.ext
    change Complex.I • (c • A.val) = c • (Complex.I • A.val)
    exact smul_comm _ _ _

theorem skew_finrank (N : ℕ) : Module.finrank ℝ (skewSpace N) = N^2 := by
  have h := (hermSkewEquiv N).finrank_eq
  have h2 := (hermToSkew N).finrank_eq
  rw [Module.finrank_prod, h2] at h
  have hmat : Module.finrank ℝ (Mat N) = N^2*2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex, pow_two]
  rw [hmat] at h
  omega

def traceIm (N : ℕ) : skewSpace N →ₗ[ℝ] ℝ where
  toFun X := X.val.trace.im
  map_add' X Y := by
    change (X.val+Y.val).trace.im = _
    rw [Matrix.trace_add, Complex.add_im]
  map_smul' c X := by
    change (c • X.val).trace.im = c * X.val.trace.im
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_im]
    simp

theorem skew_trace_re_zero (X : skewSpace N) : X.val.trace.re = 0 := by
  have hh := congrArg (fun A : Mat N => A.trace.re) ((mem_skewSpace _).1 X.property)
  change X.valᴴ.trace.re = (-X.val).trace.re at hh
  rw [Matrix.trace_conjTranspose, Matrix.trace_neg, Complex.neg_re, Complex.star_def, Complex.conj_re] at hh
  linarith

theorem traceIm_surjective (hN : 0 < N) : Function.Surjective (traceIm N) := by
  intro x
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let A : Mat N := (Complex.I * (x / (N:ℝ) : ℝ)) • (1 : Mat N)
  have hA : A ∈ skewSpace N := by
    apply (mem_skewSpace _).2
    dsimp [A]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul]
  refine ⟨⟨A,hA⟩,?_⟩
  change A.trace.im = x
  dsimp [A]
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_im,
    Complex.natCast_im, Complex.natCast_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.ofReal_re]
  field_simp
  simp only [Fintype.card_fin]
  ring

def lieKerTraceEquiv (N : ℕ) : sunLieAlgebra N ≃ₗ[ℝ] (traceIm N).ker where
  toFun X := ⟨⟨X.val,(mem_skewSpace _).2 (lie_skew X)⟩, by
    change X.val.trace.im = 0
    rw [lie_trace, Complex.zero_im]⟩
  invFun X := ⟨X.val.val, ⟨(mem_skewSpace _).1 X.val.property, by
    apply Complex.ext
    · rw [skew_trace_re_zero, Complex.zero_re]
    · have h : X.val.val.trace.im = 0 := X.property
      rw [h, Complex.zero_im]⟩⟩
  left_inv X := by apply Subtype.ext; rfl
  right_inv X := by apply Subtype.ext; apply Subtype.ext; rfl
  map_add' X Y := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' c X := by apply Subtype.ext; apply Subtype.ext; rfl

/-- The actual Lie algebra dimension, proved by the real matrix decomposition
and the onto imaginary-trace map, rather than an assumed generator count. -/
theorem sunLie_finrank (hN : 0 < N) :
    Module.finrank ℝ (sunLieAlgebra N) = N^2-1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (traceIm N)
  rw [LinearMap.range_eq_top.mpr (traceIm_surjective hN), finrank_top,
    Module.finrank_self, ← (lieKerTraceEquiv N).finrank_eq, skew_finrank] at h
  omega

end SUNRigidity
end YMMassGap
