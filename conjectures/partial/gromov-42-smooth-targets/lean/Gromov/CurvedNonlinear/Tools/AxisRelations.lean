module

public import Gromov.CurvedNonlinear.Tools.FrameAxis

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

def segment (K : Type) [Field K] (σ : Type) (start length : ℕ) :
    (σ → PowerSeries K) →ₗ[K] Window σ K length where
  toFun z j := PowerSeries.coeff (start + j.2.val) (z j.1)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def combine (A : Matrix τ σ (PowerSeries K)) :
    (τ → PowerSeries K) →ₗ[K] (σ → PowerSeries K) where
  toFun z := z ᵥ* A
  map_add' := add_vecMul _
  map_smul' := fun c z => smul_vecMul c z A

def approximate (A : Matrix τ σ (PowerSeries K)) (d : ℕ) :=
  LinearMap.ker ((segment K σ 0 d).comp ((combine A).comp (extend K τ d)))

def lifted (A : Matrix τ σ (PowerSeries K)) (d : ℕ) :=
  (LinearMap.ker (combine A)).map (segment K τ 0 d)

variable [DecidableEq σ] {A : Matrix τ σ (PowerSeries K)} {B : Matrix σ τ (PowerSeries K)}

omit [CharZero K] in
lemma correct (h : B * A = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _))
    (d : ℕ) (z : τ → PowerSeries K) (hz : ∀ s, PowerSeries.X ^ (d+N) ∣ (z ᵥ* A) s) :
    ∃ y : τ → PowerSeries K, y ᵥ* A = 0 ∧ ∀ a, PowerSeries.X ^ d ∣ z a - y a := by
  choose v hv using hz
  have he : z ᵥ* A = (PowerSeries.X ^ (d+N) : PowerSeries K) • v := funext hv
  refine ⟨z - (PowerSeries.X ^ d : PowerSeries K) • (v ᵥ* B),?_,fun a => ?_⟩
  · rw [sub_vecMul,smul_vecMul,vecMul_vecMul,h,vecMul_smul,vecMul_one,smul_smul,he,pow_add,sub_self]
  · rw [Pi.sub_apply,sub_sub_cancel]
    exact dvd_mul_right _ _

omit [CharZero K] [Fintype τ] in
lemma extend_clip (d : ℕ) (z : Window τ K d) (a : τ) (k : Fin d) :
    PowerSeries.coeff k.val (extend K τ d z a) = z (a,k) := by
  change PowerSeries.coeff k.val (series z a) = _
  rw [series,PowerSeries.coeff_mk,dite_eq_left k.isLt]

omit [CharZero K] in
theorem lift_loss (h : B * A = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _))
    (d : ℕ) : finrank K (approximate A d) ≤ finrank K (lifted A d) + Fintype.card σ * N := by
  let R := approximate A d
  let L := lifted A d
  let f := ((segment K σ d N).comp ((combine A).comp (extend K τ d))).domRestrict R
  have hl : LinearMap.ker f ≤ L.comap R.subtype := by
    intro z hz
    let x := extend K τ d z.val
    have hh (s) : PowerSeries.X ^ (d+N) ∣ (x ᵥ* A) s := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro k hk
      by_cases hkd : k < d
      · have hv := congrFun (LinearMap.mem_ker.mp z.property) (s,⟨k,hkd⟩)
        change PowerSeries.coeff (0+k) ((x ᵥ* A) s) = 0 at hv
        rwa [zero_add] at hv
      have hv := congrFun (LinearMap.mem_ker.mp hz) (s,⟨k-d,by omega⟩)
      change PowerSeries.coeff (d+(k-d)) ((x ᵥ* A) s) = 0 at hv
      rwa [Nat.add_sub_of_le (by omega)] at hv
    obtain ⟨y,hy,he⟩ := correct h d x hh
    refine ⟨y,hy,?_⟩
    funext ⟨a,k⟩
    have hc := PowerSeries.X_pow_dvd_iff.mp (he a) k.val k.isLt
    rw [map_sub,sub_eq_zero] at hc
    change PowerSeries.coeff (0+k.val) (y a) = z.val (a,k)
    rw [zero_add,← hc]
    exact extend_clip d _ _ _
  let g : LinearMap.ker f →ₗ[K] L := ((R.subtype.comp (LinearMap.ker f).subtype)).codRestrict L
    (fun z => hl z.property)
  have hi : Function.Injective g := by
    intro a b he
    have hh := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hh)
  have hk := finrank_le_finrank_of_injective hi
  have hr := (LinearMap.range f).finrank_le
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin] at hr
  have he := f.finrank_range_add_finrank_ker
  change finrank K R ≤ finrank K L + _
  omega


omit [CharZero K] in
theorem perturb (h : B * A = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _))
    (E : Matrix τ σ (PowerSeries K)) :
    ∃ B' : Matrix σ τ (PowerSeries K),
      B' * (A + (PowerSeries.X ^ (N+1) : PowerSeries K) • E) =
        (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _) := by
  let C := (1 : Matrix σ σ (PowerSeries K)) + (PowerSeries.X : PowerSeries K) • (B * E)
  have he : PowerSeries.constantCoeff.mapMatrix C = 1 := by
    ext a b
    simp [C,RingHom.mapMatrix_apply,Matrix.one_apply,apply_ite]
  have hu : IsUnit C.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff,RingHom.map_det,he,Matrix.det_one]
    exact isUnit_one
  have hc : B * (A + (PowerSeries.X ^ (N+1) : PowerSeries K) • E) =
      (PowerSeries.X ^ N : PowerSeries K) • C := by
    rw [Matrix.mul_add,h,Matrix.mul_smul,show C = 1 + (PowerSeries.X : PowerSeries K) • (B * E) from rfl,smul_add,smul_smul,pow_succ]
  refine ⟨C⁻¹ * B,?_⟩
  rw [Matrix.mul_assoc,hc,Matrix.mul_smul,Matrix.nonsing_inv_mul _ hu]

theorem uniform_lift (hn : 0 < n) (hq : slots n < q) :
    ∃ N : ℕ, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L]
      (p : Pol n q →+* K) (j : K →+* L) (η : Fin n → L),
      ¬Ambient.Tests (RingHom.ker p) → η ≠ 0 →
      ∀ (ι : Type) [Fintype ι] (E : ι → equation n q) (w : ι → ℕ),
      Relations.gradedRows w (Frame.principal E) → Frame.coversLine p j η E →
      ∀ (i : Fin n) (Z : Matrix ι (SymSlot n) (PowerSeries L)),
      let A := frameMatrix j η i p E + (PowerSeries.X ^ (N+1) : PowerSeries L) • Z
      ∀ d : ℕ, finrank L (approximate A d) ≤ finrank L (lifted A d) + slots n * N := by
  obtain ⟨T,hT⟩ := detect_axis hn hq
  refine ⟨T.sup Probe.order,fun _ _ _ _ _ _ p j η ht hz _ _ E _ hw hc i Z => ?_⟩
  obtain ⟨B,hB⟩ := frame_inverse j η i p E (T := T) hT ht hz hw hc
  obtain ⟨B',hb⟩ := perturb hB Z
  intro A d
  rw [← symSlot_card]
  exact lift_loss hb d

end Gromov.CurvedNonlinear.Characteristic.Flow
end
