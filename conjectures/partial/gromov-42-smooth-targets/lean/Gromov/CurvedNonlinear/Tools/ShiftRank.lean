module

public import Gromov.CurvedNonlinear.Tools.KernelProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open Gromov.Curved Gromov.Curved.Conormal Gromov.Curved.Descent

variable {ι κ δ R S : Type} [Fintype ι] [CommRing R] [CommRing S]

open Gromov.Differential.Specialization Gromov.CurvedNonlinear.Characteristic
open MvPolynomial

variable {α K F : Type} [Field K] [Field F] {p : R →+* K} {r : R →+* F}

variable {σ : Type}

def shifts (A : ι → κ → MvPolynomial σ R) (T : Finset (σ →₀ ℕ)) :
    κ × (σ →₀ ℕ) → ι × ↥T → R :=
  fun j i => (monomial i.2.val 1 * A i.1 j.1).coeff j.2

def assemble (T : Finset (σ →₀ ℕ)) : (ι × ↥T → R) →ₗ[R] (ι → MvPolynomial σ R) where
  toFun w i := ∑ a : ↥T, monomial a.val (w (i,a))
  map_add' u v := by ext i : 1; simp [Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply,Finset.smul_sum,RingHom.id_apply,map_smul]

omit [Fintype ι] in
lemma assemble_apply (T : Finset (σ →₀ ℕ)) (w : ι × ↥T → R) (i : ι) :
    assemble T w i = ∑ a : ↥T, monomial a.val (w (i,a)) := rfl

omit [Fintype ι] in
lemma recover_coeffs (T : Finset (σ →₀ ℕ)) (z : ι → MvPolynomial σ R)
    (hz : ∀ i, (z i).support ⊆ T) :
    assemble T (fun i => (z i.1).coeff i.2.val) = z := by
  funext i
  rw [assemble_apply,← Finset.sum_subtype T (fun x => Iff.rfl)
    (fun a => monomial a ((z i).coeff a))]
  refine Eq.trans (Finset.sum_subset (hz i) ?_).symm (as_sum (z i)).symm
  intro a _ ha
  rw [notMem_support_iff.mp ha,map_zero]

omit [Fintype ι] in
lemma assemble_change (T : Finset (σ →₀ ℕ)) (w : ι × ↥T → R) :
    assemble T (p ∘ w) = MvPolynomial.map p ∘ assemble T w := by
  funext i
  simp only [assemble_apply,Function.comp_apply,map_sum,map_monomial]

omit [Fintype ι] in
lemma shifts_change (A : ι → κ → MvPolynomial σ R) (T : Finset (σ →₀ ℕ)) :
    change p (shifts A T) = shifts (change (MvPolynomial.map p) A) T := by
  funext j i
  simp only [change,shifts,← coeff_map,map_mul,map_monomial,map_one]

lemma assembled_kernel (A : ι → κ → MvPolynomial σ R) (T : Finset (σ →₀ ℕ))
    (w : ι × ↥T → R) : assemble T w ∈ kernel A ↔ annihilates (shifts A T) w := by
  have he (j : κ) (m : σ →₀ ℕ) :
      ((∑ i, assemble T w i • A i) j).coeff m = shifts A T (j,m) ⬝ᵥ w := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,assemble_apply,Finset.sum_mul,
      coeff_sum,dotProduct,Fintype.sum_prod_type,shifts]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [show monomial a.val (w (i,a)) = C (w (i,a)) * monomial a.val 1 by
      rw [C_mul_monomial,mul_one],mul_assoc,coeff_C_mul,mul_comm]
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
  constructor
  · intro hz j
    rw [← he,hz]
    rfl
  intro hz
  funext j
  ext m
  rw [he,hz]
  rfl

theorem shifted_lift (A : ι → κ → MvPolynomial σ R) (T : Finset (σ →₀ ℕ))
    (hr : Function.Injective r) (hs : rowRank r (shifts A T) ≤ rowRank p (shifts A T))
    {z : ι → MvPolynomial σ K} (hz : z ∈ kernel (change (MvPolynomial.map p) A))
    (ht : ∀ i, (z i).support ⊆ T) :
    z ∈ generated (fun w : kernel A => MvPolynomial.map p ∘ w.val) := by
  let x : ι × ↥T → K := fun i => (z i.1).coeff i.2.val
  have he : assemble T x = z := recover_coeffs T z ht
  have hx : annihilates (change p (shifts A T)) x := by
    rw [shifts_change,← assembled_kernel,he]
    exact hz
  obtain ⟨d,P,hd,hP,h⟩ := project_relations hr hs
  have hu := congrArg (assemble T) (h x hx)
  rw [map_sum,map_smul,he] at hu
  let H := generated (fun w : kernel A => MvPolynomial.map p ∘ w.val)
  have hh : p d • z ∈ H := by
    rw [← hu]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,assemble_change]
    refine (H.restrictScalars K).smul_mem (x i) ?_
    exact Submodule.subset_span (Set.mem_range.mpr
      ⟨⟨assemble T (P i),(assembled_kernel A T _).mpr (hP i)⟩,rfl⟩)
  have hv := (H.restrictScalars K).smul_mem (p d)⁻¹ hh
  rwa [inv_smul_smul₀ hd] at hv

theorem strict_drop (r : R →+* F) (hr : Function.Injective r)
    {A : ι → κ → MvPolynomial σ R}
    (h : ∃ z ∈ kernel (change (MvPolynomial.map p) A),
      z ∉ generated (fun w : kernel A => MvPolynomial.map p ∘ w.val)) :
    ∃ t, ∀ T : Finset (σ →₀ ℕ), t ⊆ T →
      rowRank p (shifts A T) < rowRank r (shifts A T) := by
  classical
  obtain ⟨z,hz,he⟩ := h
  refine ⟨Finset.univ.biUnion (fun i => (z i).support),fun T hT => ?_⟩
  by_contra! hh
  exact he (shifted_lift A T hr hh hz (fun i _ hx =>
    hT (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)))

end Gromov.Differential.Relations
end
