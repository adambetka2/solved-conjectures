module

public import Gromov.Curved.GradedCancel
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open Gromov.Curved Gromov.Curved.Conormal Gromov.Curved.Descent

variable {ι κ δ R S : Type} [Fintype ι] [CommRing R] [CommRing S]

abbrev kernel (A : ι → κ → R) := LinearMap.ker (Fintype.linearCombination R A)

abbrev generated (B : δ → ι → R) := Submodule.span R (Set.range B)

def exactAt (A : ι → κ → R) (B : δ → ι → R) {J : Ideal R} (hJ : J.IsPrime) :=
  kernel A ≤ sat (generated B) hJ

def change {α β : Type} (φ : R →+* S) (A : α → β → R) : α → β → S :=
  fun i j => φ (A i j)

theorem kernel_change (φ : R →+* S) {A : ι → κ → R} {z : ι → R} (hz : z ∈ kernel A) :
    φ ∘ z ∈ kernel (change φ A) := by
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hz ⊢
  funext s
  simpa only [change,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,map_zero]
    using congrArg φ (congrFun hz s)

omit [Fintype ι] in
lemma span_lift (φ : R →+* S) (hs : Function.Surjective φ) {B : δ → ι → R}
    {z : ι → S} (hz : z ∈ generated (change φ B)) :
    ∃ w ∈ generated B, φ ∘ w = z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨B i,Submodule.subset_span (Set.mem_range_self _),rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,by ext; simp⟩
  | add z y _ _ hz hy =>
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨w,hw,rfl⟩ := hy
    exact ⟨v+w,Submodule.add_mem _ hv hw,by ext; simp⟩
  | smul a z _ hz =>
    obtain ⟨b,rfl⟩ := hs a
    obtain ⟨v,hv,rfl⟩ := hz
    exact ⟨b • v,Submodule.smul_mem _ _ hv,by ext; simp⟩

theorem descend [IsNoetherianRing R] (φ : R →+* S) (hs : Function.Surjective φ)
    {A : ι → κ → R} {B : δ → ι → R} {J : Ideal S} (hJ : J.IsPrime)
    (hb : ∀ i, B i ∈ kernel A)
    (hd : ∀ z ∈ kernel A, φ ∘ z = 0 → z ∈ (Ideal.comap φ J) • kernel A)
    (h : exactAt (change φ A) (change φ B) hJ) :
    exactAt A B (hJ.comap φ) := by
  have hp := hJ.comap φ
  have hl : generated B ≤ kernel A := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hb i
  refine Local.eliminate hp (IsNoetherian.noetherian _) le_rfl
    (le_sup_right.trans (le_sat _ _)) ?_
  intro z hz
  obtain ⟨a,ha,he⟩ := h (kernel_change φ hz)
  obtain ⟨b,rfl⟩ := hs a
  obtain ⟨w,hw,hh⟩ := span_lift φ hs he
  refine ⟨b,ha,?_⟩
  have hz' : φ ∘ (b • z - w) = 0 := by
    funext i
    have hu : φ (w i) = φ b * φ (z i) := congrFun hh i
    simp [hu]
  exact Submodule.mem_sup.mpr ⟨w,hw,_,hd _ ((kernel A).sub_mem
    ((kernel A).smul_mem _ hz) (hl hw)) hz',add_sub_cancel _ _⟩

theorem descend_principal [IsNoetherianRing R] [IsDomain R]
    (φ : R →+* S) (hs : Function.Surjective φ)
    {A : ι → κ → R} {B : δ → ι → R} {J : Ideal S} (hJ : J.IsPrime)
    (hb : ∀ i, B i ∈ kernel A)
    (a : R) (ha : φ a = 0) (hd : ∀ x : R, φ x = 0 → a ∣ x)
    (h : exactAt (change φ A) (change φ B) hJ) :
    exactAt A B (hJ.comap φ) := by
  refine descend φ hs hJ hb ?_ h
  intro z hz he
  choose w hw using fun i => hd (z i) (congrFun he i)
  have he' : z = a • w := funext hw
  rw [he'] at hz ⊢
  by_cases hn : a = 0
  · rw [hn,zero_smul]
    exact Submodule.zero_mem _
  rw [LinearMap.mem_ker,map_smul] at hz
  have hw' : w ∈ kernel A := (smul_eq_zero.mp hz).resolve_left hn
  exact Submodule.smul_mem_smul (show a ∈ Ideal.comap φ J by
    rw [Ideal.mem_comap,ha]; exact J.zero_mem) hw'

end Gromov.Differential.Relations
end
