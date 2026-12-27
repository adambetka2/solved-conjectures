module

public import Gromov.CurvedNonlinear.Tools.MinorRestriction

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

omit [CharZero K] [Fintype σ] in
lemma clear_relation {S : Type} [CommRing S] [IsDomain S] (M : Matrix τ σ S)
    (h : ¬ LinearIndependent (FractionRing S)
      (Relations.change (algebraMap S (FractionRing S)) M)) :
    ∃ z : τ → S, z ᵥ* M = 0 ∧ z ≠ 0 := by
  let r := algebraMap S (FractionRing S)
  have hr := IsFractionRing.injective S (FractionRing S)
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨v,hv,a,ha⟩ := h
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) v
  choose z hz using hb
  have he (k : τ) : r (z k) = r b.val * v k := by
    rw [← Algebra.smul_def]
    exact hz k
  refine ⟨z,?_,?_⟩
  · funext s
    apply hr
    have hh := congrFun hv s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Relations.change,Pi.zero_apply] at hh
    change ∑ k, v k * r (M k s) = 0 at hh
    change r ((z ᵥ* M) s) = r 0
    simp only [vecMul,dotProduct,map_sum,map_mul,he,mul_assoc,← Finset.mul_sum,hh,mul_zero,map_zero]
  · intro hn
    have hu := he a
    rw [hn,Pi.zero_apply,map_zero] at hu
    exact mul_ne_zero ((map_ne_zero_iff r hr).mpr (nonZeroDivisors.ne_zero b.property)) ha hu.symm

omit [CharZero K] in
lemma depend [NoZeroDivisors R] {w : τ → R} (hw : w ᵥ* A = 0) (hn : w ≠ 0) :
    ∃ z : τ → PowerSeries K, z ᵥ* A.map φ = 0 ∧ z ≠ 0 := by
  classical
  apply clear_relation
  intro hi
  let ρ := (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))).comp φ
  have hj : LinearIndependent (FractionRing (PowerSeries K)) (Relations.change ρ A) := hi
  obtain ⟨d,G,hd,hG⟩ := Relations.dual_rows A hj
  have hd' : d ≠ 0 := fun h => hd (by rw [h,map_zero])
  apply hn
  funext b
  rw [vecMul_eq_sum] at hw
  have hh := congrArg (fun x => x ⬝ᵥ G b) hw
  simp only [sum_dotProduct,smul_dotProduct,hG,smul_eq_mul,zero_dotProduct,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  exact (mul_eq_zero.mp hh).resolve_right hd'

omit [CharZero K] [Fintype σ] in
lemma primitive {M : Matrix τ σ (PowerSeries K)} {w : τ → PowerSeries K}
    (hw : w ᵥ* M = 0) (hn : w ≠ 0) :
    ∃ z : τ → PowerSeries K, z ᵥ* M = 0 ∧ ∃ a, PowerSeries.constantCoeff (z a) ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have he : ∃ k, PowerSeries.coeff k (w a) ≠ 0 := by
    by_contra! h
    exact ha (PowerSeries.ext fun k => by rw [h,Pi.zero_apply,map_zero])
  obtain ⟨k,hk⟩ := he
  clear ha hn
  induction k generalizing w with
  | zero => exact ⟨w,hw,a,by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]⟩
  | succ k ih =>
    by_cases h : ∀ b, PowerSeries.constantCoeff (w b) = 0
    · choose v hv using fun b => PowerSeries.X_dvd_iff.mpr (h b)
      have hh : w = (PowerSeries.X : PowerSeries K) • v := funext hv
      rw [hh,smul_vecMul] at hw
      rw [hv,← pow_one PowerSeries.X,PowerSeries.coeff_X_pow_mul] at hk
      exact ih (smul_eq_zero.mp hw |>.resolve_left PowerSeries.X_ne_zero) hk
    push Not at h
    exact ⟨w,hw,h⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
