module

public import Gromov.CurvedNonlinear.Tools.AxisRelations

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

open Matrix Module LinearMap

variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

variable {R : Type} [CommRing R] (A : Matrix τ σ R) (φ : R →+* PowerSeries K)

def restricted : Submodule (PowerSeries K) (τ → PowerSeries K) :=
  Submodule.span _ {u | ∃ w : τ → R, w ᵥ* A = 0 ∧ u = φ ∘ w}

def fromRing (d : ℕ) : Submodule K (Window τ K d) :=
  ((restricted A φ).restrictScalars K).map (segment K τ 0 d)

omit [CharZero K] in
lemma error_inherited [DecidableEq σ] {f : R} {B : Matrix σ τ R}
    (h : B * A = f • (1 : Matrix _ _ _)) (z : τ → PowerSeries K) :
    φ f • z - ((z ᵥ* A.map φ) ᵥ* B.map φ) ∈ restricted A φ := by
  classical
  let Q : Matrix τ τ R := f • (1 : Matrix _ _ _) - A * B
  have he : Q * A = 0 := by
    rw [show Q = _ from rfl,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_assoc,h,Matrix.mul_smul,Matrix.mul_one,sub_self]
  have hm : z ᵥ* Q.map φ ∈ restricted A φ := by
    rw [vecMul_eq_sum]
    refine Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨Q a,congrArg (fun M => M a) he,rfl⟩
  have hu : Q.map φ = φ f • (1 : Matrix τ τ _) - A.map φ * B.map φ := by
    ext a b : 1
    simp [Q,Matrix.one_apply,Matrix.mul_apply,apply_ite]
  rw [hu,vecMul_sub,vecMul_smul,vecMul_one,← vecMul_vecMul] at hm
  exact hm

omit [CharZero K] in
lemma inherited_shift [DecidableEq σ] [DecidableEq τ] {f : R} {B : Matrix σ τ R}
    (h : B * A = f • (1 : Matrix _ _ _)) (hd : φ f ∣ PowerSeries.X ^ N)
    (d : ℕ) {z : Window τ K d} (hz : z ∈ approximate (A.map φ) d) :
    sectionMap ((PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix τ τ _)) d z ∈ fromRing A φ d := by
  obtain ⟨c,hc⟩ := hd
  let u := series z
  let v := (u ᵥ* A.map φ) ᵥ* B.map φ
  have hw (s : σ) : PowerSeries.X ^ d ∣ (u ᵥ* A.map φ) s := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    have hh := congrFun (LinearMap.mem_ker.mp hz) (s,⟨k,hk⟩)
    change PowerSeries.coeff (0+k) ((u ᵥ* A.map φ) s) = 0 at hh
    rwa [zero_add] at hh
  have hv (a : τ) : PowerSeries.X ^ d ∣ c * v a :=
    dvd_mul_of_dvd_right (Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left (hw s) _) _
  refine ⟨c • (φ f • u - v),(restricted A φ).smul_mem _ (error_inherited A φ h u),?_⟩
  funext ⟨a,k⟩
  change PowerSeries.coeff (0+k.val) ((c • (φ f • u - v)) a) =
    PowerSeries.coeff k.val ((((PowerSeries.X ^ N : PowerSeries K) •
      (1 : Matrix τ τ _)) *ᵥ u) a)
  rw [zero_add,smul_mulVec,one_mulVec,smul_sub,smul_smul,mul_comm c,← hc,
    Pi.sub_apply,map_sub,Pi.smul_apply c,smul_eq_mul,PowerSeries.X_pow_dvd_iff.mp (hv a) _ k.isLt,sub_zero]

omit [CharZero K] in
theorem restriction_bound [DecidableEq σ] {f : R} {B : Matrix σ τ R}
    (h : B * A = f • (1 : Matrix _ _ _)) (hd : φ f ∣ PowerSeries.X ^ N) (d : ℕ) :
    finrank K (approximate (A.map φ) d) ≤ finrank K (fromRing A φ d) + Fintype.card τ * N := by
  classical
  let M := approximate (A.map φ) d
  let C : Matrix τ τ (PowerSeries K) := (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix τ τ (PowerSeries K))
  let g := (sectionMap C d).domRestrict M
  have hr : LinearMap.range g ≤ fromRing A φ d := by
    rintro _ ⟨z,rfl⟩
    exact inherited_shift A φ h hd d z.property
  let l : LinearMap.ker g →ₗ[K] LinearMap.ker (sectionMap C d) :=
    (M.subtype.comp (LinearMap.ker g).subtype).codRestrict _ (fun z => z.property)
  have hl : Function.Injective l := by
    intro a b he
    have hh := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hh)
  have hk := (finrank_le_finrank_of_injective hl).trans
    (section_bound (A := C) (B := 1) (N := N) (Matrix.one_mul C) d)
  have hs := Submodule.finrank_mono hr
  have he := g.finrank_range_add_finrank_ker
  change finrank K M ≤ _
  omega


omit [CharZero K] [Fintype σ] in
lemma restricted_relations : (restricted A φ).restrictScalars K ≤ LinearMap.ker (combine (A.map φ)) := by
  intro z hz
  change z ∈ restricted A φ at hz
  change z ᵥ* A.map φ = 0
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    funext s
    simpa only [vecMul,dotProduct,Pi.zero_apply,map_sum,map_mul,map_zero,Function.comp_apply,
      Matrix.map_apply] using congrArg φ (congrFun hw s)
  | zero => rw [zero_vecMul]
  | add _ _ _ _ hx hy => rw [add_vecMul,hx,hy,zero_add]
  | smul a _ _ hx => rw [smul_vecMul,hx,smul_zero]

omit [CharZero K] [Fintype σ] in
lemma fromRing_le (d : ℕ) : fromRing A φ d ≤ lifted (A.map φ) d :=
  Submodule.map_mono (restricted_relations A φ)

omit [CharZero K] [Fintype σ] in
lemma lifted_le (M : Matrix τ σ (PowerSeries K)) (d : ℕ) :
    lifted M d ≤ approximate M d := by
  rintro _ ⟨z,hz,rfl⟩
  let x := extend K τ d (segment K τ 0 d z)
  have he (a) : PowerSeries.X ^ d ∣ x a - z a := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub]
    change PowerSeries.coeff k (extend K τ d _ a) - _ = _
    rw [extend_clip d _ a ⟨k,hk⟩]
    change PowerSeries.coeff (0+k) (z a) - _ = _
    rw [zero_add,sub_self]
  have hw (s) : PowerSeries.X ^ d ∣ (x ᵥ* M) s := by
    have hh : (x-z) ᵥ* M = x ᵥ* M := by
      rw [sub_vecMul,show z ᵥ* M = 0 from hz,sub_zero]
    rw [← hh]
    exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (he a) _
  apply LinearMap.mem_ker.mpr
  funext ⟨s,k⟩
  change PowerSeries.coeff (0+k.val) ((x ᵥ* M) s) = 0
  rw [zero_add]
  exact PowerSeries.X_pow_dvd_iff.mp (hw s) _ k.isLt

end Gromov.CurvedNonlinear.Characteristic.Flow
end
