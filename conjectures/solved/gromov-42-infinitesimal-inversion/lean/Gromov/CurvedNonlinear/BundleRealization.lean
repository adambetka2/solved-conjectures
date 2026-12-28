module

public import Gromov.CurvedNonlinear.RiemannianPrediction
public import Gromov.CurvedNonlinear.LiftSection
public import Gromov.CurvedNonlinear.TangentGraph

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold

namespace Gromov.Curved

theorem bundle_realization : BundleRealization := by
  intro n q hq M N _ _ _ _ _ _ _ _ _ _ _ _ h hh hn J
  have hm := hh.pseudo hn
  obtain ⟨a,ha⟩ := lift_section hm
  obtain ⟨_,U,_,_,_,_,hu,hd,_,_,hr⟩ := graph_realization n q hq M N _ hm
  refine ⟨a,U,ha,hu,hd,?_⟩
  intro f hf g hg
  obtain ⟨V,_,_,hs,hF⟩ := hr f hf _ hg.chart
  refine ⟨tangentGraph f V,hs,?_⟩
  intro x
  obtain ⟨hp,hi,he⟩ := hF x
  refine ⟨hp,hi,fun u v => ?_⟩
  exact (ha.2.2.1 _ _ _).trans ((he u v).trans (tensorValue_chartTensor g x u v))

end Gromov.Curved
end
