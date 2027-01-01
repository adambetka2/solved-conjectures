module

public import FiniteGLR.Statement
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Set

namespace FiniteGLR

variable {X M G : Type} [TopologicalSpace X] [TopologicalSpace M] {p : X → M}
    [Group G] (e : G ≃* deck p)

def deckSum [Fintype G] {E : Type} [AddCommMonoid E] [Module ℝ E]
    (c : G → E) (f : X → ℝ) (x : X) : E :=
  ∑ g, f (e g • x) • c g

abbrev Tube := ℂ × R 3

def normalAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : C(Tube, X)) (f : X → E) (g : G) (r : ℝ) (y : R 3) : E :=
  Real.circleAverage (fun z => f (e g • L (z,y))) 0 r

theorem lift_tube (hp : IsCoveringMap p) (hs : Function.Surjective p) (i : C(Tube, M)) :
    ∃ L : C(Tube, X), p ∘ L = i := by
  obtain ⟨x,hx⟩ := hs (i 0)
  obtain ⟨L,⟨_,hL⟩,_⟩ := hp.existsUnique_continuousMap_lifts i 0 x hx
  exact ⟨L,hL⟩

theorem lift_returns {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    (hp : IsCoveringMap p) {i : C(Tube, M)} (γ : C(A, Tube)) (δ : C(A, X))
    (hδ : p ∘ δ = i ∘ γ) {a b : A} (h : γ a = γ b) : δ a = δ b := by
  obtain ⟨L,⟨ha,hL⟩,_⟩ := hp.existsUnique_continuousMap_lifts i (γ a) (δ a) (congrFun hδ a)
  have he : δ = L ∘ γ := hp.eq_of_comp_eq δ.continuous (L.continuous.comp γ.continuous)
    (by rw [← Function.comp_assoc, hL, hδ]) a ha.symm
  exact (congrFun he a).trans ((congrArg L h).trans (congrFun he b).symm)

omit [TopologicalSpace M] in
theorem deckSum_total [Fintype G] {E : Type} [AddCommMonoid E] [Module ℝ E]
    (c : G → E) (f : X → ℝ) (x : X) :
    ∑ h, deckSum e c f (e h • x) = (∑ h, f (e h • x)) • ∑ g, c g := by
  unfold deckSum
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => by
    rw [show (Equiv.mulLeft g) h = g * h from rfl, map_mul, mul_smul])

variable [PreconnectedSpace X]

theorem deck_free (hp : IsCoveringMap p) (x : X) {g : G} (h : e g • x = x) : g = 1 := by
  have he := hp.eq_of_comp_eq (continuous_const_smul (e g)) continuous_id (deck.comp_eq (e g)) x h
  apply e.injective
  rw [map_one]
  exact Subtype.ext (Homeomorph.ext (fun y => congrFun he y))

variable [T2Space X] [SigmaCompactSpace X] [ChartedSpace (R 5) X] [IsManifold 𝓘(ℝ,R 5) ∞ X]
    [Fintype G]

theorem sheet_bump (hp : IsCoveringMap p) {L : C(Tube, X)}
    (hi : Function.Injective (p ∘ L)) {K : Set Tube} (hK : IsCompact K) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ,R 5) 𝓘(ℝ,ℝ) ∞ f ∧ (∀ t ∈ K, f (L t) = 1) ∧
      ∀ g : G, g ≠ 1 → ∀ t ∈ K, f (e g • L t) = 0 := by
  let D : Set X := ⋃ g : {g : G // g ≠ 1}, (fun t => e g.val • L t) '' K
  have hD : IsCompact D := isCompact_iUnion fun g =>
    hK.image ((continuous_const_smul (e g.val)).comp L.continuous)
  have hdis : Disjoint D (L '' K) := by
    rw [Set.disjoint_left]
    rintro _ hd ⟨u,_,rfl⟩
    obtain ⟨g,t,_,ht⟩ := Set.mem_iUnion.mp hd
    have htu : t = u := hi ((deck.proj_smul (e g.val) (L t)).symm.trans (congrArg p ht))
    subst u
    exact g.property (deck_free e hp (L t) ht)
  obtain ⟨f,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,R 5)
    (n := ⊤) hD.isClosed (hK.image L.continuous).isClosed hdis
  refine ⟨f, f.contMDiff, fun t ht => hone (Set.mem_image_of_mem L ht), ?_⟩
  intro g hg t ht
  exact hzero (Set.mem_iUnion.mpr ⟨⟨g,hg⟩,t,ht,rfl⟩)

theorem normalAverage_deckSum (hp : IsCoveringMap p) (L : C(Tube, X))
    (hi : Function.Injective (p ∘ L)) {K : Set (R 3)} (hK : IsCompact K) (d : ℝ) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ,R 5) 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (c : G → E) (g : G) (r : ℝ), |r| ≤ d → ∀ y ∈ K,
        normalAverage e L (deckSum e c f) g r y = c g⁻¹ := by
  classical
  obtain ⟨f,hf,hone,hzero⟩ := sheet_bump e hp hi ((isCompact_closedBall (0 : ℂ) d).prod hK)
  refine ⟨f,hf,?_⟩
  intro E _ _ _ c g r hr y hy
  apply Real.circleAverage_const_on_circle
  intro z hz
  have hzy : (z,y) ∈ (Metric.closedBall (0 : ℂ) d) ×ˢ K :=
    ⟨Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hz).le.trans hr), hy⟩
  unfold deckSum
  rw [Finset.sum_eq_single_of_mem g⁻¹ (Finset.mem_univ _)]
  · rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, hone _ hzy, one_smul]
  · intro b _ hb
    rw [← mul_smul, ← map_mul, hzero _ (mt mul_eq_one_iff_eq_inv.mp hb) _ hzy, zero_smul]

theorem normalAverage_vanishes_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hp : IsCoveringMap p) (L : C(Tube, X)) (hi : Function.Injective (p ∘ L))
    (c : G → E) (r : ℝ) (y : R 3) :
    (∀ f : X → ℝ, ContMDiff 𝓘(ℝ,R 5) 𝓘(ℝ,ℝ) ∞ f →
      ∀ g, normalAverage e L (deckSum e c f) g r y = 0) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨f,hf,ha⟩ := normalAverage_deckSum e hp L hi (isCompact_singleton (x := y)) |r|
    funext g
    have hu := ha E c g⁻¹ r le_rfl y rfl
    rw [inv_inv, h f hf] at hu
    exact hu.symm
  · rintro rfl f _ g
    simp [normalAverage, deckSum, Real.circleAverage_const]

theorem zeroSum_witness {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hp : IsCoveringMap p) (L : C(Tube, X)) (hi : Function.Injective (p ∘ L))
    (c : G → E) (hc : ∑ g, c g = 0) {g : G} (hne : c g⁻¹ ≠ 0)
    {K : Set (R 3)} (hK : IsCompact K) (d : ℝ) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ,R 5) 𝓘(ℝ,ℝ) ∞ f ∧
      (∀ x, ∑ h, deckSum e c f (e h • x) = 0) ∧
      ∀ r : ℝ, |r| ≤ d → ∀ y ∈ K, normalAverage e L (deckSum e c f) g r y ≠ 0 := by
  obtain ⟨f,hf,ha⟩ := normalAverage_deckSum e hp L hi hK d
  refine ⟨f,hf,fun x => ?_,fun r hr y hy => ?_⟩
  · rw [deckSum_total, hc, smul_zero]
  · rwa [ha E c g r hr y hy]

end FiniteGLR
end
