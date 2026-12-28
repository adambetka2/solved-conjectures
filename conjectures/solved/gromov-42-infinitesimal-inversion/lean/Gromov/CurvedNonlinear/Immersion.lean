module

public import Gromov.CurvedNonlinear.InversionStatements

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets CurvedNonlinearAudit

namespace Gromov.Curved

variable {n q : ℕ}

lemma change_eval (h : R q → Mat q) (X V : R n → R q) (x u v : R n) :
    contract (change h X V x) u v =
      contract (fderiv ℝ h (X x) (V x)) (fderiv ℝ X x u) (fderiv ℝ X x v) +
      contract (h (X x)) (fderiv ℝ V x u) (fderiv ℝ X x v) +
      contract (h (X x)) (fderiv ℝ X x u) (fderiv ℝ V x v) := by
  rw [Atlas.expand _ _ _ u v, Atlas.expand _ _ _ u v, Atlas.expand _ _ _ u v]
  conv_lhs => unfold contract
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    dsimp only [change]
    ring

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {U : Set (M → N)} {h : Tensors q N}

section

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma square_test {c : Chart n M} {x : R n} (hx : x ∈ c.val.target) (i : Fin n) :
    ∃ g : Tensors n M, SmoothTensor g ∧ ∀ u : R n, contract (g c x) u u = u i * u i := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨K,hK,hi,hk⟩ := exists_compact_between isCompact_singleton c.val.open_source
    (singleton_subset_iff.mpr (c.val.map_target hx))
  obtain ⟨χ,hχ,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R n) (n := ⊤) isClosed_singleton hi
  let A : R n → Mat n := fun _ j k => if j = i ∧ k = i then 1 else 0
  have ha : SymmetricOn univ A := by intro _ _ j k; simp only [A, and_comm]
  have h1 := singleton_subset_iff.mp (subset_interior_iff_mem_nhdsSet.mpr hχ)
  refine ⟨Freedom.localTensor c χ A, Freedom.tensor (scalar_of_smooth χ.contMDiff)
    hK.isClosed h₀ (fun _ hz => ⟨hk hz, mem_univ _⟩) (fun _ => contDiffAt_const) ha, ?_⟩
  intro u
  rw [Freedom.on_chart hx (interior_subset h1)]
  simp [contract,A,ite_mul,ite_and]

theorem Inverts.chart_injective (hi : Inverts n h U) (hf : f ∈ U)
    {c : Chart n M} {d : Chart q N} {x : R n} (hx : x ∈ domain f c d) :
    Function.Injective (fderiv ℝ (inCharts f c d) x) := by
  obtain ⟨_,_,_,_,_,_,H⟩ := hi
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  funext i
  obtain ⟨g,hg,he⟩ := square_test hx.1 i
  obtain ⟨V,_,hV⟩ := H f hf g hg
  have hz := he u
  rw [← (hV c d x hx).1,change_eval,hu] at hz
  simpa [contract,eq_comm] using hz

variable [IsManifold 𝓘(ℝ,R q) ∞ N]

theorem Inverts.immersion (hi : Inverts n h U) (hs : Smooth n q f) (hf : f ∈ U) (p : M) :
    IsDiffImmersionAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p := by
  let c := achart (R n) p
  let d := achart (R q) (f p)
  have hp : p ∈ c.val.source := mem_chart_source _ _
  have hx : c.val p ∈ domain f c d := by
    refine ⟨c.val.map_source hp, ?_⟩
    change f (c.val.symm (c.val p)) ∈ d.val.source
    rw [c.val.left_inv hp]
    exact mem_chart_source _ _
  have hd := (smooth_iff_contMDiff.mp hs p).mdifferentiableAt (by simp)
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hj : Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) p f)
      (extChartAt 𝓘(ℝ,R n) p p)) := by
    simpa [writtenInExtChartAt, inCharts, c, d, extChartAt, achart] using hi.chart_injective hf hx
  exact (tangentSpaceCastModel 𝓘(ℝ,R q) (f p)).symm.injective.comp
    (hj.comp (tangentSpaceCastModel 𝓘(ℝ,R n) p).injective)

end

end Gromov.Curved
end
