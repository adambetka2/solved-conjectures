module

public import Gromov.Curved.GradedRecovery
public import Gromov.Curved.GradedCancel
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Specialization

open Gromov.Curved.Descent Gromov.Curved.Conormal TensorProduct

variable {R S F K : Type} [CommRing R] [CommRing S] [Field F] [Field K]

theorem common_field {r : R →+* F} {s : R →+* K} (h : RingHom.ker r = RingHom.ker s) :
    ∃ (L : Type) (_ : Field L) (i : F →+* L) (j : K →+* L), ∀ a, i (r a) = j (s a) := by
  let P := RingHom.ker r
  let B := FractionRing (R ⧸ P)
  have := RingHom.ker_isPrime r
  let u : B →+* F := IsFractionRing.lift
    (RingHom.lift_injective_of_ker_le_ideal P (fun _ hx => hx) (le_refl (RingHom.ker r)))
  let v : B →+* K := IsFractionRing.lift
    (RingHom.lift_injective_of_ker_le_ideal P (fun _ hx => h.le hx) h.ge)
  let _ := u.toAlgebra
  let _ := v.toAlgebra
  let i : F →ₐ[B] F ⊗[B] K := Algebra.TensorProduct.includeLeft
  let j : K →ₐ[B] F ⊗[B] K := Algebra.TensorProduct.includeRight
  obtain ⟨M,hM⟩ := Ideal.exists_maximal (F ⊗[B] K)
  let q := Ideal.Quotient.mk M
  refine ⟨_,Ideal.Quotient.field M,q.comp i.toRingHom,q.comp j.toRingHom,fun a => ?_⟩
  apply congrArg q
  have hh : i (u (algebraMap (R ⧸ P) B (Ideal.Quotient.mk P a))) =
      j (v (algebraMap (R ⧸ P) B (Ideal.Quotient.mk P a))) :=
    (i.commutes _).trans (j.commutes _).symm
  simp only [u,v,IsFractionRing.lift_algebraMap] at hh
  exact hh

lemma normalize {r : R →+* F} {s : R →+* K} (h : RingHom.ker r = RingHom.ker s)
    {z : K} (hz : z ≠ 0) :
    ∃ ρ : K →+ F, ρ z = 1 ∧ ∀ x a, ρ (x * s a) = ρ x * r a := by
  obtain ⟨L,hL,i,j,he⟩ := common_field h
  let _ := i.toAlgebra
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F ((map_ne_zero_iff j j.injective).mpr hz)
  refine ⟨f.toAddMonoidHom.comp j.toAddMonoidHom,hf,fun x a => ?_⟩
  change f (j (x * s a)) = f (j x) * r a
  rw [map_mul,← he,mul_comm (j x),show i (r a) * j x = r a • j x from rfl,map_smul,smul_eq_mul,mul_comm]

variable {ι : Type} {σ : R →+* S} {φ : S →+* K} {U : Submodule R (ι → R)}

def image (σ : R →+* S) (U : Submodule R (ι → R)) : Submodule S (ι → S) :=
  Submodule.span S {w | ∃ v ∈ U, w = σ ∘ v}

lemma clear {r : R →+* F} (hf : ∀ t, ∃ d a, r d ≠ 0 ∧ r a = r d * t)
    {ρ : K →+ F} (h : ∀ x a, ρ (x * (φ.comp σ) a) = ρ x * r a)
    {w : ι → S} (hw : w ∈ image σ U) (x : K) :
    ∃ d v, r d ≠ 0 ∧ v ∈ U ∧ ∀ i, r (v i) = r d * ρ (x * φ (w i)) := by
  induction hw using Submodule.span_induction generalizing x with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    obtain ⟨d,a,hd,ha⟩ := hf (ρ x)
    refine ⟨d,a • v,hd,U.smul_mem _ hv, fun i => ?_⟩
    change r (a * v i) = r d * ρ (x * (φ.comp σ) (v i))
    rw [map_mul,h,ha,mul_assoc]
  | zero => exact ⟨1,0,by simp,U.zero_mem,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,y,ha,hy,ey⟩ := hu x
    obtain ⟨b,z,hb,hz,ez⟩ := hv x
    refine ⟨a*b,b • y + a • z,by rw [map_mul]; exact mul_ne_zero ha hb,
      U.add_mem (U.smul_mem _ hy) (U.smul_mem _ hz), fun i => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,ey,ez,mul_add]
    ring
  | smul a v _ ih =>
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc] using ih (x * φ a)

theorem local_span [Fintype ι] {f : S} (hn : φ f ≠ 0)
    (h : ∀ w : ι → R, f • (σ ∘ w) ∈ image σ U) :
    ⊤ ≤ sat U (RingHom.ker_isPrime (φ.comp σ)) := by
  classical
  let P := RingHom.ker (φ.comp σ)
  have hp := RingHom.ker_isPrime (φ.comp σ)
  obtain ⟨F,hF,r,hr,hf⟩ := fraction_at P hp
  obtain ⟨ρ,hρ,hh⟩ := normalize hr hn
  refine Local.eliminate (J := ⊤) hp Module.Finite.fg_top le_rfl ?_ ?_
  · rw [sup_top_eq]; exact le_sat _ hp
  intro w _
  obtain ⟨d,v,hd,hv,he⟩ := clear hf hh (h w) 1
  refine ⟨d,fun hh => hd (hr.ge hh),Submodule.mem_sup.mpr ⟨v,hv,d • w - v,?_,add_sub_cancel _ _⟩⟩
  have hz (i : ι) : (d • w - v) i ∈ P := by
    rw [← hr,RingHom.mem_ker,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,he]
    change r d * r (w i) - r d * ρ (1 * φ (f * σ (w i))) = 0
    rw [one_mul,map_mul,← RingHom.comp_apply,hh,hρ,one_mul,sub_self]
  have hb : ∑ i, (d • w - v) i • (Pi.single i (1 : R) : ι → R) = d • w - v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hb]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (hz i) Submodule.mem_top)

theorem finite_image (hf : (image σ U).FG) :
    ∃ V : Submodule R (ι → R), V.FG ∧ V ≤ U ∧ image σ V = image σ U := by
  obtain ⟨T,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  choose v hv hv' using fun w : ↥T => ht w.property
  let V := Submodule.span R (Set.range v)
  have hl : V ≤ U := Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact hv w)
  refine ⟨V,Submodule.fg_span (Set.finite_range v),hl,le_antisymm ?_ ?_⟩
  · apply Submodule.span_mono
    rintro w ⟨x,hx,rfl⟩
    exact ⟨_,hl hx,rfl⟩
  unfold image
  rw [he]
  apply Submodule.span_mono
  intro w hw
  exact ⟨v ⟨w,hw⟩,Submodule.subset_span (Set.mem_range_self _),hv' ⟨w,hw⟩⟩

theorem larger_image {V W : Submodule R (ι → R)} (hv : V ≤ W) (hw : W ≤ U)
    (he : image σ V = image σ U) : image σ W = image σ U := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro w ⟨x,hx,rfl⟩
    exact ⟨_,hw hx,rfl⟩
  rw [← he]
  apply Submodule.span_mono
  rintro w ⟨x,hx,rfl⟩
  exact ⟨_,hv hx,rfl⟩

end Gromov.Differential.Specialization
end
