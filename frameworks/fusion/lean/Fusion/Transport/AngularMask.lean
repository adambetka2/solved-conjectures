module

public import Fusion.Transport.AngularRisk
public import Fusion.Transport.AngularCharge
public import Fusion.Transport.AngularBound

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry Probe Probe.Experiment Angular

theorem angular_table : AngularTableTarget := by
  intro B m₀ s₀ hm hs
  obtain ⟨A,β₀,ha,h₀,hy⟩ := angular_bound B 1 m₀ s₀ zero_le_one hm hs
  let C := 2*A+1
  have hc : 1 ≤ C := by dsimp [C]; linarith
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨1/C^2,C,β₀,by positivity,hc,h₀,?_⟩
  intro E S k θ hd hh hb hl hv hw hβ hC
  have hβ' := hd.fast
  have hn : 0 < E.ε := pos_of_mul_pos_right (hc'.trans_le hC) hβ'.le
  have hp := length_pos hh
  have h (u e j : ℝ) (hu : |u| ≤ E.Ω) (hj : |j| ≤ E.Ω)
      (F G : Flux S) (hf : F.turns k θ e E.β (0+j) B.Ω) (hg : G.turns k θ e E.β (u+j) B.Ω)
      (p t : ℝ) (hm' : |p| * E.h ≤ 1) :=
    hy S F G k θ e E.β (0+j) (u+j) p t hb hl hv hw hβ
      (hh.modes hd hu hj hm').1 (hh.modes hd (by rw [abs_zero]; exact hd.2.1) hj hm').2
      (hh.modes hd hu hj hm').2 hf hg
  refine ⟨fun u _ => nominal_table hd hb u,?_,?_⟩
  · refine obstruction_of_shift hd hb (by unfold foldScale; positivity) ?_
    intro u e j hx hu hj F G hf hg p t hm'
    exact charged_tolerance hd hC (le_max_left _ _) (fold_charge hd hc hn hh hw hx hm' j)
      (h u e j hu hj F G hf hg p t hm').1
  intro hz
  refine obstruction_of_shift hd hb (by unfold straightScale; positivity) ?_
  intro u e j hx hu hj F G hf hg p t hm'
  exact charged_tolerance hd hC (le_max_left _ _) (straight_charge hd hc hn hh hw hx hm' j)
    ((h u e j hu hj F G hf hg p t hm').2 hz)

end Fusion.Transport
