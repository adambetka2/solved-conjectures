module

public import Gromov.CurvedNonlinear.MultiplicityStatement
public import Gromov.CurvedNonlinear.Deformations

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Set Targets Rigidity Unification Bendings Curved Lifting

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] [ConnectedSpace M]

theorem case42_iff_background (hn : 0 < n) : Case42 n q ↔ Background42 n q :=
  (CurvedNonlinear.sharp_threshold n q hn).1.trans (sharp_background hn).symm

theorem flexible_class (hn : 0 < n) (hq : slots n < q) : FlexibleClass n q M := by
  obtain ⟨k,C,S,hg,hi,ho,hl,he,hp,ha⟩ := Paths.generic (M := M) hn hq
  refine ⟨k,C,S,hg,hi,ho,hl,hp,ha,fun X hx => ?_⟩
  have hw : Law n (identityMetric q) X := fun _ _ p _ hd h =>
    density (inverse_as_curved hi) identity_ok.1 (smooth_std.mpr (hg.1 X hx).1) hx p hd h
  exact ⟨hw,abundant_of_law hq hw,he X hx,Paths.realize hg ha hx (he X hx),
    translate hl hx,many ((Nat.zero_le _).trans_lt hq) hl hx⟩

theorem rigid_class (hn : 0 < n) (hq : q < slots n) : RigidClass n q M := by
  obtain ⟨U,hu,h⟩ := strong76 (M := M) hn hq
  refine ⟨U,hu,fun X hx => ?_⟩
  obtain ⟨hr,hf,hg,hk⟩ := h X hx
  refine ⟨hr,hf,hg,hk,zero_on_support hf hk,?_,one hg⟩
  intro Y hy p e
  exact funext fun z => fixed hg hf isOpen_univ isConnected_univ hy (mem_univ p) e (mem_univ z)

theorem multiplicity_criterion : MultiplicityCriterion := by
  intro n q hn hp hne M _ _ _ _ _ _ _ hi
  have hs := (CurvedNonlinear.sharp_threshold n q hn).1
  have hb := case42_iff_background (q := q) hn
  have h0 := not_congr hb
  obtain ⟨ha,hg,hv,hk⟩ := unified_background hn hp hne hi
  obtain ⟨hm,ht,hf,hu⟩ := geometric_tests hn hp hne hi
  have hrig : ¬ Case42 n q → RigidClass n q M := by
    intro h
    exact rigid_class hn (by rw [hs] at h; omega)
  refine ⟨hb.trans ha,hs.trans (Bendings.dichotomy hn hp hne hi).2.symm,
    hb.trans hg,hb.trans ht,hb.trans hm,⟨fun h => flexible_class hn (hs.mp h),?_⟩,
    h0.trans hv,h0.trans hk,⟨?_,?_⟩,h0.trans hf,h0.trans hu,⟨hrig,?_⟩⟩
  · rintro ⟨k,C,S,hu',_,_,_,_,_,h⟩
    refine (hb.trans ha).mpr ⟨ClassOf C S,⟨hu'.1,?_,fun X hX => hu'.2.2 X hX.1⟩,
      fun X hx => (h X hx).2.1⟩
    intro X hx
    obtain ⟨w,hw⟩ := hu'.2.1 X hx
    exact ⟨w,fun Y hY => hw Y hY.1⟩
  · intro h
    obtain ⟨U,hU,H⟩ := hrig h
    exact ⟨U,hU,fun X hx => (H X hx).2.2.1⟩
  · rintro ⟨U,hU,H⟩
    exact (h0.trans hu).mpr ⟨U,hU,fun X hx => one (H X hx)⟩
  · rintro ⟨U,hU,H⟩
    exact (h0.trans hk).mpr ⟨U,hU,fun X hx => (H X hx).2.2.2.1⟩

end Gromov.Freedom
end
