module

public import Gromov.EqualMetrics.ShiftGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module Set
variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

abbrev size (L : E →ₗ[ℝ] F) := finrank ℝ (LinearMap.range L)

lemma size_closed (k : ℕ) :
    IsClosed {L : E →L[ℝ] F | size L.toLinearMap ≤ k} := by
  rw [← isOpen_compl_iff]
  convert isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F) (k+1) using 1
  ext L
  simp only [mem_compl_iff,mem_ofPred_eq,not_le,LinearMap.rank,size,← finrank_eq_rank]
  exact_mod_cast (show _ ↔ k+1 ≤ finrank ℝ (LinearMap.range L.toLinearMap) from Iff.rfl)

lemma size_add (A B : E →ₗ[ℝ] F) : size (A+B) ≤ size A + size B :=
  (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma size_smul (A : E →ₗ[ℝ] F) (c : ℝ) : size (c • A) ≤ size A := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨c • x,map_smul _ _ _⟩

lemma size_sum {ι : Type} (A : ι → E →ₗ[ℝ] F) {k : ℕ} (h : ∀ i, size (A i) ≤ k)
    (s : Finset ι) : size (∑ i ∈ s, A i) ≤ k * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,size]
    have h : LinearMap.range (0 : E →ₗ[ℝ] F) = ⊥ := LinearMap.range_eq_bot.mpr rfl
    rw [h,finrank_bot]
    exact Nat.zero_le _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,mul_add,mul_one,add_comm (k * s.card)]
    exact (size_add _ _).trans (Nat.add_le_add (h a) ih)

lemma size_span (D : W →ₗ[ℝ] (E →ₗ[ℝ] F)) {k : ℕ} {S : Set W}
    (h : ∀ w ∈ S, size (D w) ≤ k) {w : W} (hw : w ∈ Submodule.span ℝ S) :
    size (D w) ≤ k * finrank ℝ (Submodule.span ℝ S) := by
  classical
  obtain ⟨b,hb,he,hl⟩ := exists_linearIndependent ℝ S
  let := hl.finite
  let := Fintype.ofFinite b
  have hc := linearIndependent_iff_card_eq_finrank_span.mp hl
  rw [Subtype.range_coe,Set.finrank,he] at hc
  rw [← he,← (Subtype.range_coe (s := b))] at hw
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  rw [map_sum,← hc,← Finset.card_univ]
  exact size_sum _ (fun i => by rw [map_smul]; exact (size_smul _ _).trans (h _ (hb i.property))) _

lemma homogenize (S : Set (R q)) {t : R q} (ht : t ∈ closure (convexHull ℝ S)) :
    (t,(1 : ℝ)) ∈ Submodule.span ℝ ((fun z => (z,(1 : ℝ))) '' S) := by
  let M := Submodule.span ℝ ((fun z => (z,(1 : ℝ))) '' S)
  let A := {z : R q | (z,(1 : ℝ)) ∈ M}
  have hc : IsClosed A := M.isClosed_of_finiteDimensional.preimage
    (continuous_id.prodMk continuous_const)
  have he : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    have hh := M.add_mem (M.smul_mem a (show (x,(1 : ℝ)) ∈ M from hx))
      (M.smul_mem b (show (y,(1 : ℝ)) ∈ M from hy))
    change (a • x + b • y,(1 : ℝ)) ∈ M
    simpa [Prod.mk_add_mk,Prod.smul_mk,hab] using hh
  have hsub : S ⊆ A := fun z hz => Submodule.subset_span
    (show (z,(1 : ℝ)) ∈ (fun u => (u,(1 : ℝ))) '' S from ⟨z,hz,rfl⟩)
  exact closure_minimal (convexHull_min hsub he) hc ht

end Gromov.EqualMetrics.Normal
end
