module

public import Fusion.Transport.EdgeDensity
public import Fusion.Transport.EdgeSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Set

variable {S : Cell} {t d k : ℝ}

def outsideRoot (S : Cell) (k : ℝ) : Prop :=
  deriv (sampleLabel S k) (S.d-S.w-S.b) ≤ 0 ∨
    0 ≤ deriv (sampleLabel S k) (S.d+S.w+S.b)

theorem compact_core (S : Cell) (k t d : ℝ) : IsCompact {x | inCore S k t d x} := by
  have hh : IsCompact {x : ℝ | |x-S.d| ≤ S.w+S.b} := by
    simpa only [Metric.closedBall,Real.dist_eq] using isCompact_closedBall S.d (S.w+S.b)
  exact hh.inter_right (isClosed_le ((label_continuous S k).sub continuous_const).abs continuous_const)

theorem edge_taper (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (he : outsideRoot S k)
    (t : ℝ) (hd : 0 < d) :
    ∃ x y T, x ≤ y ∧ 0 ≤ T ∧ S.m*T*(y-x) ≤ 16*d ∧
      taper S (fun z => lowLabel (4*d) (sampleLabel S k z-t)) x y T := by
  let A := {x | inCore S k t d x}
  have ha (z : ℝ) (hz : |z-S.d| ≤ S.w+S.b)
      (hp : 0 < lowLabel (4*d) (sampleLabel S k z-t)) : z ∈ A :=
    Classical.byContradiction fun h => (ne_of_gt hp) (core_out hd hz h)
  by_cases hn : A.Nonempty
  · obtain ⟨x,hx⟩ := (compact_core S k t d).exists_isLeast hn
    obtain ⟨y,hy⟩ := (compact_core S k t d).exists_isGreatest hn
    have hxy := hx.2 hy.1
    have hc : S.d-S.w-S.b ≤ x := by linarith [(abs_le.mp hx.1.1).1]
    have hc' : y ≤ S.d+S.w+S.b := by linarith [(abs_le.mp hy.1.1).2]
    have hI (z : ℝ) (hz : |z-S.d| ≤ S.w+S.b)
        (hp : 0 < lowLabel (4*d) (sampleLabel S k z-t)) : z ∈ Icc x y :=
      ⟨hx.2 (ha z hz hp),hy.2 (ha z hz hp)⟩
    rcases he with h | h
    · refine ⟨x,y,y-(S.d-S.w-S.b),hxy,sub_nonneg.mpr (hc.trans hxy),
        (left_edge hk hm hu hxy hc h).trans ((le_abs_self _).trans (core_span hx.1 hy.1)),?_⟩
      intro z hz hp
      have hh := hI z hz hp
      exact ⟨hh,by linarith only [hh.2,neg_le_abs (z-S.d)]⟩
    · refine ⟨x,y,S.d+S.w+S.b-x,hxy,sub_nonneg.mpr (hxy.trans hc'),
        (right_edge hk hm hu hxy hc' h).trans ((le_abs_self _).trans (core_span hy.1 hx.1)),?_⟩
      intro z hz hp
      have hh := hI z hz hp
      exact ⟨hh,by linarith only [hh.1,le_abs_self (z-S.d)]⟩
  · exact ⟨0,0,0,le_rfl,le_rfl,by simp; positivity,fun z hz hp => (hn ⟨z,ha z hz hp⟩).elim⟩

theorem edge_core (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hw : 0 < S.w) (hp : 0 < S.p)
    (he : outsideRoot S k) (t : ℝ) (hd : 0 < d) :
    coreMass S k t d ≤ 8*d/(S.m*S.b*S.w) := by
  obtain ⟨x,y,T,hxy,hT,hb,hf⟩ := edge_taper hk hm hu he t hd
  refine (tapered_mass (core_continuous S k t d) hp hw hxy hT
    (fun _ => (lowLabel_range _ _).2) hf).trans ?_
  have h := S.width
  field_simp
  linarith only [hb]

theorem edge_envelope (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hw : 0 < S.w) (hp : 0 < S.p)
    (he : outsideRoot S k) (t : ℝ) (hd : 0 < d) :
    envelope S k t d ≤ 2*(8*d/(S.m*S.b*S.w)) := by
  have hb := S.width
  refine envelope_bound S k t (P := fun a b => b = 8*a/(S.m*S.b*S.w)) ?_ hd rfl
  rintro a _ ha rfl
  exact ⟨by positivity,edge_core hk hm hu hw hp he t ha,
    8*(4*a)/(S.m*S.b*S.w),le_of_eq (by ring),rfl⟩

end Island

end Fusion.Transport
