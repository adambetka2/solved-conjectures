module

public import Gromov.EqualMetrics.PairedPencil

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module Set
variable {J : First n q} {B : Second n q} {p : ℕ}

def scaled (b : R q) : (R q × ℝ) →ₗ[ℝ] Twin q :=
  (LinearMap.fst ℝ (R q) ℝ).prod ((LinearMap.snd ℝ (R q) ℝ).smulRight b)

lemma scaled_one (t b : R q) : scaled b (t,1) = (t,b) := by
  change (t,(1:ℝ) • b) = _
  rw [one_smul]

lemma average_size (hi : Function.Injective (fun u => (J u).1)) (b : R q)
    {k : ℕ} {S : Set (R q)} (h : ∀ s ∈ S, pull J (s,b) = 0 ∧ size (difference B (s,b)) ≤ k)
    {t : R q} (ht : t ∈ closure (convexHull ℝ S)) :
    pull J (t,b) = 0 ∧ size (difference B (t,b)) ≤ k * (q+1-n) := by
  let L := (pull J).comp (scaled b)
  let D := (difference B).comp (scaled b)
  let U := (fun z => (z,(1 : ℝ))) '' S
  have hn : Submodule.span ℝ U ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    change pull J (scaled b (s,1)) = 0
    rw [scaled_one]
    exact (h s hs).1
  have hd : ∀ w ∈ U, size (D w) ≤ k := by
    rintro _ ⟨s,hs,rfl⟩
    change size (difference B (scaled b (s,1))) ≤ k
    rw [scaled_one]
    exact (h s hs).2
  have ho : Function.Surjective L := by
    intro w
    obtain ⟨v,hv⟩ := left_surj J hi w
    refine ⟨(v,0),?_⟩
    change pull J (v,(0:ℝ) • b) = w
    rw [zero_smul]
    exact hv
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top,finrank_fin_fun,finrank_prod,
    finrank_fin_fun,finrank_self] at he
  have hle : finrank ℝ (Submodule.span ℝ U) ≤ q+1-n :=
    (Submodule.finrank_mono hn).trans (by omega)
  rw [← scaled_one t b]
  exact ⟨hn (homogenize S ht),(size_span D hd (homogenize S ht)).trans (Nat.mul_le_mul_left k hle)⟩

lemma coverage_bound (L : R q →ₗ[ℝ] R n) (ho : Function.Surjective L)
    (P : R q →ₗ[ℝ] R n) (D : R n →ₗ[ℝ] R n)
    (hh : ∀ v, ∃ w, P w = v ∧ L w ∈ LinearMap.range D) :
    n + n ≤ q + size D := by
  let V := (LinearMap.range D).comap L
  let M := L.comp V.subtype
  have h : Function.Surjective (P.comp V.subtype) := by
    intro v
    obtain ⟨w,hw,he⟩ := hh v
    exact ⟨⟨w,he⟩,hw⟩
  have hl := (P.comp V.subtype).finrank_range_le
  rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_fin_fun] at hl
  have hr : LinearMap.range M ≤ LinearMap.range D := by
    rintro _ ⟨w,rfl⟩
    exact w.property
  have hk : finrank ℝ (LinearMap.ker M) ≤ finrank ℝ (LinearMap.ker L) := by
    let A := V.subtype.comp (LinearMap.ker M).subtype
    have hi : Function.Injective A := fun _ _ he => Subtype.ext (Subtype.ext he)
    rw [← LinearMap.finrank_range_of_inj hi]
    apply Submodule.finrank_mono
    rintro _ ⟨w,rfl⟩
    exact w.property
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top,finrank_fin_fun,finrank_fin_fun] at he
  have hm := M.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_mono hr
  unfold size
  omega

end Gromov.EqualMetrics.Normal
end
