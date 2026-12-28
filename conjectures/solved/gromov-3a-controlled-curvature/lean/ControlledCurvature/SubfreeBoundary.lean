module

public import ControlledCurvature.SliceCoordinates
public import ControlledCurvature.FreeLayers

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

def Layers (g : Space → Mat 5) (D : Space → ℝ) : ℕ → Space → Prop
  | 0, x => D x ≠ 0
  | k+1, x =>
    ∃ (p : Plane → Space) (V : Set Plane), ExponentialSlice g x p V ∧
      ∀ᶠ y in 𝓝 x, y ∉ p '' V → Layers g D k y

def RuledAt (g : Space → Mat 5) (A : Set Space) (x : Space) : Prop :=
  ∃ (p : Plane → Space) (V : Set Plane), ExponentialSlice g x p V ∧
    ∀ᶠ u in 𝓝 (0:Plane), p u ∈ A

def Hypersurface (g : Space → Mat 5) (A : Set Space) (x : Space) : Prop :=
  x ∈ A ∧ (∀ᶠ y in 𝓝 x, y ∈ A → RuledAt g A y) ∧
    ∃ d : Space → ℝ, ContDiffAt ℝ ∞ d x ∧ fderiv ℝ d x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ A → d y = 0

variable {g : Space → Mat 5} {D : Space → ℝ} {k : ℕ} {x : Space}

lemma layers_of_freeLayers {F : Space → R 20} {h : R 20 → Mat 20}
    (hu : ∀ᶠ y in 𝓝 x, FreeAt h F y → D y ≠ 0) (hs : FreeLayersAt g h F k x) :
    Layers g D k x := by
  induction k generalizing x with
  | zero => exact hu.self_of_nhds hs
  | succ k ih =>
    obtain ⟨p,V,hp,hk⟩ := hs
    refine ⟨p,V,hp,?_⟩
    filter_upwards [hk,eventually_eventually_nhds.mpr hu] with y hy hh
    exact fun hn => ih hh (hy hn)

lemma layers_nonzero (hl : Layers g D k x) : ∃ y, D y ≠ 0 := by
  induction k generalizing x with
  | zero => exact ⟨x,hl⟩
  | succ k ih =>
    obtain ⟨p,V,hp,hh⟩ := hl
    obtain ⟨c⟩ := slice_coordinates hp
    have hc : c.e 0 = x := (c.sheet 0).trans hp.2.2.2.1
    rw [← hc] at hh
    have he := (c.e.continuousAt c.center).tendsto.eventually hh
    have ht : Tendsto (fun t : ℝ => ((0:Plane),t)) (𝓝[>] 0) (𝓝 (0:Box)) :=
      (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
    obtain ⟨t,h1,h2,h3⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (ht.eventually (he.and c.off))).exists
    exact ih (h2 (h3 h1.ne'))

private lemma slice_away {p : Plane → Space} {V : Set Plane}
    (c : SliceChart p V) (hp : p 0 = x)
    (h : ∀ᶠ y in 𝓝 x, y ∉ p '' V → Layers g D k y)
    (hi : ∀ y, (∀ᶠ z in 𝓝 y, Layers g D k z) → y ∉ boundary D) :
    ∀ᶠ z in 𝓝 (0:Box), z.2 ≠ 0 → c.e z ∉ boundary D := by
  have he : c.e 0 = x := (c.sheet 0).trans hp
  rw [← he] at h
  have ht := (c.e.continuousAt c.center).tendsto.eventually h
  have hh : ∀ᶠ z in 𝓝 (0:Box), z.2 ≠ 0 → Layers g D k (c.e z) := by
    filter_upwards [ht,c.off] with z hz ha
    exact fun hn => hz (ha hn)
  filter_upwards [c.e.open_source.mem_nhds c.center,eventually_eventually_nhds.mpr hh]
    with z hz ha
  intro hn
  apply hi
  have hne := (continuous_snd.continuousAt (x := z)).eventually_ne hn
  filter_upwards [c.e.image_mem_nhds hz (ha.and hne)] with y hy
  obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hy
  exact hw hw'

private lemma layer_patch (hc : Continuous D)
    (hi : ∀ y, (∀ᶠ z in 𝓝 y, Layers g D k z) → y ∉ boundary D)
    (hl : Layers g D (k+1) x) (hb : x ∈ boundary D) :
    RuledAt g (boundary D) x ∧
    ∃ d : Space → ℝ, ContDiffAt ℝ ∞ d x ∧ fderiv ℝ d x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ boundary D → d y = 0 := by
  obtain ⟨p,V,hp,h⟩ := hl
  obtain ⟨c⟩ := slice_coordinates hp
  have hx : p 0 = x := hp.2.2.2.1
  have he : c.e 0 = x := (c.sheet 0).trans hx
  have ho := slice_away c hx h hi
  constructor
  · refine ⟨p,V,hp,?_⟩
    have hb' : c.e 0 ∈ boundary D := he.symm ▸ hb
    simpa only [c.sheet] using boundary_patch hc c.center hb' ho
  obtain ⟨d,hd,hne,hd0⟩ := c.defining
  rw [hx] at hd hne hd0
  refine ⟨d,hd,hne,?_⟩
  have hn := c.e.image_mem_nhds c.center (ho.and
    (continuous_fst.continuousAt (x := (0:Box)) (hp.1.mem_nhds hp.2.1)))
  rw [he] at hn
  filter_upwards [hn,hd0] with y hy hh
  obtain ⟨⟨u,t⟩,⟨hu,hv⟩,rfl⟩ := hy
  intro hy
  apply hh
  have ht : t = 0 := by_contra fun ht => hu ht hy
  subst t
  exact ⟨u,hv,(c.sheet u).symm⟩

theorem boundary_hypersurface (hc : Continuous D) (hl : ∀ x, ∃ n, Layers g D n x)
    (hb : (boundary D).Nonempty) : ∃ x, Hypersurface g (boundary D) x := by
  by_contra hn
  have aux (n : ℕ) (y : Space) (h : ∀ᶠ z in 𝓝 y, Layers g D n z) : y ∉ boundary D := by
    induction n generalizing y with
    | zero => exact fun hh => (show D y ≠ 0 from h.self_of_nhds) (boundary_zero hc hh)
    | succ n ih =>
      intro hh
      refine hn ⟨y,hh,?_,(layer_patch hc ih h.self_of_nhds hh).2⟩
      exact h.mono fun z hz hy => (layer_patch hc ih hz hy).1
  have patch (y : Space) (hy : y ∈ boundary D) :
      RuledAt g (boundary D) y ∧
      ∃ d : Space → ℝ, ContDiffAt ℝ ∞ d y ∧ fderiv ℝ d y ≠ 0 ∧
        ∀ᶠ z in 𝓝 y, z ∈ boundary D → d z = 0 := by
    obtain ⟨_ | n,hl'⟩ := hl y
    · exact False.elim ((show D y ≠ 0 from hl') (boundary_zero hc hy))
    exact layer_patch hc (aux n) hl' hy
  obtain ⟨x,hx⟩ := hb
  exact hn ⟨x,hx,Eventually.of_forall fun y hy => (patch y hy).1,(patch x hx).2⟩

end Obstruction

end Gromov.Controlled
end
