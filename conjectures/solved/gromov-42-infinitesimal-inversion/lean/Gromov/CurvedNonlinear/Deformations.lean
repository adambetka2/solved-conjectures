module

public import Gromov.CurvedNonlinear.GenericImmersions

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets CurvedNonlinearAudit

namespace Gromov.CurvedNonlinear

open Curved

variable {n q : ℕ}

theorem deformations_of_inversion (hc : Case42 n q) : DeformationCase n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U,hu,hi,ho,hl⟩ := case42_nonlinear hc M N h hh
  refine ⟨U,hu,hi,ho,hl,fun f hf => ?_⟩
  have hs := hu.1 f hf
  exact ⟨hi.immersion hs hf,fun _ _ p _ hd hp => Freedom.density hi hh.1 hs hf p hd hp,
    Bendings.Ambient.splice hi hh.1 hs hf⟩

theorem deformations (hq : slots n < q) : DeformationCase n q :=
  deformations_of_inversion (infinitesimal_inversion hq)

theorem DeformationCase.nonlinear (hd : DeformationCase n q) : NonlinearCase42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U,hu,hi,ho,hl,_⟩ := hd M N h hh
  exact ⟨U,hu,hi,ho,hl⟩

theorem NonlinearCase42.inversion (hc : NonlinearCase42 n q) : Case42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U,hu,hi,_⟩ := hc M N h hh
  exact ⟨U,hu,hi⟩

theorem sharp_threshold : SharpThreshold := by
  intro n q hn
  have h := Unification.exact_remainder.mp conjecture42 n q hn
  exact ⟨h,⟨fun i => h.mp i.toCase42,fun hq => (h.mpr hq).immersions⟩,
    ⟨fun i => h.mp i.inversion,nonlinear_inversion⟩,
    ⟨fun i => h.mp i.nonlinear.inversion,deformations⟩⟩

section Euclidean

open Compare Unification

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {U : Set (M → R q)}

theorem euclidean_pullback (f : M → R q) :
    pullback (n := n) (identityMetric q) f = metric f := by
  funext c x i j
  unfold pullback
  rw [in_std]
  exact identity_contract _ _ _

theorem euclidean_inverse (hi : Inverts n (identityMetric q) U) : Infinitesimal n U := by
  obtain ⟨a,b,Ω,r,hr,ho,hv⟩ := hi
  refine ⟨a,b,fun c => Ω c (std q),fun c => r c (std q),fun c => hr c (std q),?_,?_⟩
  · intro f hf c x hx
    exact ho f hf c (std q) x ⟨hx,trivial⟩
  intro f hf g hg
  obtain ⟨V,hV,he⟩ := hv f hf g hg
  refine ⟨V (std q),fun c => ?_,?_,?_⟩
  · rw [← dom_std f c (std q)]
    exact hV.1 c (std q)
  · intro c x hx
    funext i j
    rw [← (he c (std q) x ⟨hx,trivial⟩).1,identity_change]
    rfl
  · exact fun c x hx => (he c (std q) x ⟨hx,trivial⟩).2

theorem euclidean_openness (ho : CurvedLocallyOpen n q (identityMetric q) U) :
    LocallyOpen n U := by
  intro f hf v
  obtain ⟨w,hw⟩ := ho f hf (Curved.expand v f)
  refine ⟨w,fun g hg hc => ?_⟩
  simp only [euclidean_pullback] at hw
  obtain ⟨Y,hy,hc',hg'⟩ := hw g hg hc
  exact ⟨Y,hy,fun i y hi => (hc' i y hi).2,hg'⟩

theorem euclidean_generic [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] (hu : Generic n q U) (hi : Inverts n (identityMetric q) U) :
    GoodSet n U := by
  refine ⟨?_,?_,?_⟩
  · intro f hf
    refine ⟨smooth_std.mp (hu.1 f hf),fun c x hx => ?_⟩
    exact hi.chart_injective hf (c := c) (d := std q) (x := x) ⟨hx,trivial⟩
  · intro f hf
    obtain ⟨w,hw⟩ := hu.2.1 f hf
    refine ⟨shrink w,fun Y hY hclose => hw Y (smooth_std.mpr hY) ?_⟩
    intro i y hy
    rw [Compare.only (w.dst i)]
    exact ⟨trivial,hclose i y hy⟩
  · intro f hf w
    obtain ⟨Y,hy,hc⟩ := hu.2.2 f (smooth_std.mpr hf) (Curved.expand w f)
    exact ⟨Y,hy,fun i y hi => (hc i y hi).2⟩

theorem euclidean_deformations : EuclideanDeformations := by
  intro n q hq M _ _ _ _ _ _
  obtain ⟨U,hu⟩ := deformations hq M (R q) (identityMetric q) identity_ok
  exact ⟨U,euclidean_generic hu.1 hu.2.1,euclidean_inverse hu.2.1,euclidean_openness hu.2.2.1,hu⟩

theorem microflexibility : Targets.Microflexibility := by
  intro n q _ hq M _ _ _ _ _ _
  obtain ⟨U,hu,hi,_⟩ := euclidean_deformations n q hq M
  exact ⟨U,hu,hi⟩

end Euclidean

end Gromov.CurvedNonlinear
end
