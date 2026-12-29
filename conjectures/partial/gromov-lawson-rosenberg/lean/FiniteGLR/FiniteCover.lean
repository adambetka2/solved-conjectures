module

public import FiniteGLR.KernelSamples
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Set Filter Topology

namespace FiniteGLR

variable {M X G : Type} [TopologicalSpace M] [TopologicalSpace X] {p : X → M}
    [SimplyConnectedSpace X] [Group G]

theorem deck_transitive [LocallyPathConnectedSpace X] (hp : IsCoveringMap p)
    {x y : X} (h : p x = p y) : ∃ f : deck p, f • x = y := by
  let P : C(X,M) := ⟨p,hp.continuous⟩
  obtain ⟨f,⟨hf,hpf⟩,_⟩ := hp.existsUnique_continuousMap_lifts P x y h.symm
  obtain ⟨g,⟨hg,hpg⟩,_⟩ := hp.existsUnique_continuousMap_lifts P y x h
  change p ∘ f = p at hpf
  change p ∘ g = p at hpg
  have hl : g ∘ f = id := hp.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
    (by rw [← Function.comp_assoc, hpg, hpf]; rfl) x (by simp [hf,hg])
  have hr : f ∘ g = id := hp.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
    (by rw [← Function.comp_assoc, hpf, hpg]; rfl) y (by simp [hf,hg])
  let e : X ≃ X := ⟨f,g,fun z => congrFun hl z, fun z => congrFun hr z⟩
  let d : X ≃ₜ X := ⟨e, f.continuous, g.continuous⟩
  exact ⟨⟨d,hpf⟩,hf⟩

theorem finite_cover_compact [CompactSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    [Finite G] (hs : Function.Surjective p) (hp : IsCoveringMap p) (e : G ≃* deck p) : CompactSpace X := by
  let _ : ChartedSpace M X := ⟨Set.univ, fun x => (hp.isLocalHomeomorph x).choose,
    fun x => (hp.isLocalHomeomorph x).choose_spec.1, fun _ => mem_univ _⟩
  let _ := ChartedSpace.locallyCompactSpace M X
  let _ := ChartedSpace.locallyPathConnectedSpace M X
  choose K hk hm using (fun x : X => exists_compact_mem_nhds x)
  let U := fun x => p '' interior (K x)
  have hc : IsCompact (Set.range p) := (Set.range_eq_univ.mpr hs).symm ▸ isCompact_univ
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun _ => hp.isOpenMap _ isOpen_interior)
    (by
      rintro _ ⟨x,rfl⟩
      exact mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hm x),rfl⟩)
  let B := fun x : X => ⋃ g : G, (fun z => e g • z) '' K x
  have hB (x) : IsCompact (B x) :=
    isCompact_iUnion fun g => (hk x).image (continuous_const_smul (e g))
  have he : (⋃ x ∈ t, B x) = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨x,hx⟩ := mem_iUnion.mp (ht (mem_range_self z))
    obtain ⟨hx',y,hy,hp'⟩ := mem_iUnion.mp hx
    obtain ⟨d,hd⟩ := deck_transitive hp hp'
    obtain ⟨g,rfl⟩ := e.surjective d
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx',
      mem_iUnion.mpr ⟨g,y,interior_subset hy,hd⟩⟩⟩
  exact isCompact_univ_iff.mp (he ▸ t.finite_toSet.isCompact_biUnion (fun x _ => hB x))

theorem odd_five_index : OddFiveIndex := by
  intro G _ _ hg M _ _ _ _ _ _ _ g S X _ _ proj hs hp e
  let _ := ChartedSpace.locallyPathConnectedSpace (R 5) M
  let _ := finite_cover_compact hs hp e
  exact (S.five_zero_iff_finite proj e hg).mpr (S.kernel_finite hp)

abbrev ToralGroup := Multiplicative (Fin 5 → ZMod 3)

theorem toral_odd : Odd (Nat.card ToralGroup) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  decide

theorem Conjecture.toral_psc (h : Conjecture)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (R 5) M]
    [IsManifold 𝓘(ℝ,R 5) ∞ M] (g : Metric 5 M) (S : SpinAtlas g)
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (proj : X → M)
    (hs : Function.Surjective proj) (hp : IsCoveringMap proj)
    (e : ToralGroup ≃* deck proj) : AdmitsPSC 5 M :=
  (h ToralGroup 5 le_rfl M g S X proj hs hp e).mpr
    (odd_five_index ToralGroup toral_odd M g S X proj hs hp e)

end FiniteGLR
end
