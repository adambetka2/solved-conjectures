module

public import Gromov.EqualMetrics.TupleTarget
public import Gromov.EqualMetrics.Hypersurface
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric

lemma inclusion_continuous : Continuous (inclusion (n := n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simp only [inclusion,Fin.snoc_last]; exact continuous_const
  | cast j => simp only [inclusion,Fin.snoc_castSucc]; exact continuous_apply j

theorem tuple_obstruction : TupleObstruction := by
  intro n k hn hk r hr _
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have hb : b ≠ a := by simp [a,b]
  let f (i : Fin k) : R n → R (n+1) := if i = a then inclusion else fun _ => 0
  have hf (i : Fin k) : Continuous (f i) := by
    unfold f
    split
    · exact inclusion_continuous
    · exact continuous_const
  obtain ⟨ε,hε,he⟩ := hypersurface n hn
  refine ⟨f,hf,closedBall 0 1,isCompact_closedBall _ _,ε,hε,?_⟩
  rintro ⟨g,hg,hi,hm,ha⟩
  apply he (g a) (g b) ((hg a).of_le hr) ((hg b).of_le hr) (hi a) (hi b) (hm a b)
  intro x hx
  exact ⟨by simpa [f] using ha a x hx,by simpa [f,hb] using ha b x hx⟩

#print axioms hypersurface
#print axioms smooth_obstruction
#print axioms tuple_obstruction

end Gromov.EqualMetrics.Normal
end
