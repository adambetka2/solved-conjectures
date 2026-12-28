module

public import Gromov.CurvedNonlinear.Immersion

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets CurvedNonlinearAudit

namespace Gromov.Curved

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]

private lemma dense_inside {X : Type} [TopologicalSpace X] {U S : Set X}
    (hd : Dense U) (hi : U ⊆ S) : Dense ((Subtype.val : S → X) ⁻¹' U) := by
  apply dense_iff_inter_open.mpr
  intro V hv
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hv
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,hu⟩ := dense_iff_inter_open.mp hd W hw ⟨x.val,hx⟩
  exact ⟨⟨y,hi hu⟩,hy,hu⟩

local instance : TopologicalSpace (SmoothMaps n q M N) := strongWhitney n q M N

theorem Case42.immersions (hc : Case42 n q) : ImmersionCase n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ h hh S
  by_cases ne : Nonempty M ∧ Nonempty N
  · obtain ⟨hm,hn⟩ := ne
    obtain ⟨U,hu,hi⟩ := hc M N h hh
    obtain ⟨ho,hd⟩ := generic_whitney hu
    have hs : {f : SmoothMaps n q M N | ⇑f ∈ U} ⊆ S :=
      fun f hf => hi.immersion (hu.1 f hf) hf
    exact ⟨_,ho,hd,hs,ho.preimage continuous_subtypeVal,dense_inside hd hs,
      inverts_derivative hh.1 hi⟩
  have hs : (univ : Set (SmoothMaps n q M N)) ⊆ S :=
    fun f _ x => (ne ⟨⟨x⟩,⟨f x⟩⟩).elim
  refine ⟨univ,isOpen_univ,dense_univ,hs,isOpen_univ,dense_univ,0,0,
    fun _ _ => univ,fun _ _ _ => 0,fun _ _ => ⟨isOpen_univ,contDiffOn_const⟩,
    fun _ _ _ _ _ _ => mem_univ _,?_⟩
  intro f _ g _
  refine ⟨fun _ _ => 0,⟨fun _ _ => contDiffOn_const,fun _ _ _ _ _ => (map_zero _).symm⟩,?_⟩
  intro c d x _
  exact (ne ⟨⟨c.val.symm x⟩,⟨f (c.val.symm x)⟩⟩).elim

theorem generic_immersions : GenericImmersions := by
  intro n q hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (zero_source q).immersions
  change slots n + n ≤ q at hq
  exact (infinitesimal_inversion (show slots n < q by omega)).immersions

variable [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {U : Set (SmoothMaps n q M N)} {h : Tensors q N}

theorem derivative_inverts (hh : SmoothTensor h) (hi : DerivativeInversion h U) :
    Inverts n h ((fun f : SmoothMaps n q M N => ⇑f) '' U) := by
  obtain ⟨a,b,Ω,r,hr,ho,hv⟩ := hi
  refine ⟨a,b,Ω,r,hr,?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact ho f hf
  rintro _ ⟨f,hf,rfl⟩ g hg
  obtain ⟨V,hV,he⟩ := hv f hf g hg
  refine ⟨V,hV,fun c d x hx => ⟨?_,(he c d x hx).2⟩⟩
  funext i j
  have hs := smooth_iff_contMDiff.mpr f.contMDiff
  have ha := (domain_isOpen hs.1 c d).mem_nhds hx
  have hb : inCharts f c d x ∈ d.val.target := d.val.map_source hx.2
  exact (first_variation
    (((hh.1 d).contDiffAt (d.val.open_target.mem_nhds hb)).differentiableAt (by simp))
    (((hs.2 c d).contDiffAt ha).differentiableAt (by simp))
    (((hV.1 c d).contDiffAt ha).differentiableAt (by simp)) i j).unique ((he c d x hx).1 i j)

theorem whitney_generic [Nonempty M] [T2Space M] [SecondCountableTopology M]
    (ho : IsOpen U) (hd : Dense U) :
    Generic n q ((fun f : SmoothMaps n q M N => ⇑f) '' U) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨f,_,rfl⟩
    exact smooth_iff_contMDiff.mpr f.contMDiff
  · rintro _ ⟨f,hf,rfl⟩
    obtain ⟨w,hw⟩ := window_basis ho f hf
    refine ⟨w,fun g hg hc => ?_⟩
    let G : SmoothMaps n q M N := ⟨g,smooth_iff_contMDiff.mp hg⟩
    exact ⟨G,hw G hc,rfl⟩
  intro f hf w
  let F : SmoothMaps n q M N := ⟨f,smooth_iff_contMDiff.mp hf⟩
  have ho' : IsOpen {g : SmoothMaps n q M N | Close w g} :=
    TopologicalSpace.isOpen_generateFrom_of_mem (g := chartWindows n q M N) ⟨F,w,rfl⟩
  obtain ⟨g,hg,hu⟩ := dense_iff_inter_open.mp hd _ ho' ⟨F,curved_close_self w⟩
  exact ⟨g,⟨g,hu,rfl⟩,hg⟩

theorem ImmersionCase.toCase42 (hc : ImmersionCase n q) : Case42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U,ho,hd,_,_,_,hi⟩ := hc M N h hh
  exact ⟨_,whitney_generic ho hd,derivative_inverts hh.1 hi⟩

end Gromov.Curved
end
