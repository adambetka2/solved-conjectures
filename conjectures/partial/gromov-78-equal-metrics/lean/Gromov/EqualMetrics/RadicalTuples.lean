module

public import Gromov.EqualMetrics.RadicalGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Gromov.Lorentz

lemma no_density {p k : ℕ} (h : cubeExclusion n p) (hk : 2 ≤ k) :
    ¬ SmoothDensity n k (n+p) := by
  intro hd
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have hb : b ≠ a := by simp [a,b]
  let I (x : R n) : R (n+p) := Fin.append x (0 : R p)
  have hc : Continuous I := by
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left j => simp only [I,Fin.append_left]; exact continuous_apply _
    | right j => simp only [I,Fin.append_right]; exact continuous_const
  let f (i : Fin k) := if i = a then I else fun _ => 0
  have hf (i : Fin k) : Continuous (f i) := by
    unfold f
    split
    · exact hc
    · exact continuous_const
  obtain ⟨ε,hε,he⟩ := h
  obtain ⟨g,hg,hm,ha⟩ := hd (R n) f hf (fun _ => ε) continuous_const (fun _ => hε)
  have hi (j : Fin k) (x : R n) : Function.Injective (fderiv ℝ (g j) x) :=
    (hg j).2 (reflChart n) x (Set.mem_univ _)
  apply he (g a) (g b) (smoothMap_rn_iff.mp (hg a).1) (smoothMap_rn_iff.mp (hg b).1)
    (hi a) (hi b) (hm a b)
  intro x _
  refine ⟨?_,by simpa [f,hb] using ha b x⟩
  have ht : ‖g a x - I x‖ < ε := by simpa [f] using ha a x
  have he' : dropTail n p (I x) = x := funext (Fin.append_left x (0 : R p))
  change ‖dropTail n p (g a x) - x‖ < ε
  have hh := (drop_norm (n := n) (p := p) (g a x - I x)).trans_lt ht
  rwa [map_sub,he'] at hh

theorem radical_tuples : RadicalTuples :=
  fun n p _k hn hk => no_density (radical_exclusion n p hn) hk

end Gromov.EqualMetrics.Normal
end
