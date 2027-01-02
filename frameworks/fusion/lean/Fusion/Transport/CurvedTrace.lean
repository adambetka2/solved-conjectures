module

public import Fusion.Transport.LineEquation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry

variable {S : Cell} {ρ θ k σ x y : ℝ}

theorem length_lower (ha : admissible S k θ) (hρ : 0 < ρ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) (ht : ρ/4 ≤ |pinch (S.R*S.Q) (x*y)|) :
    ρ/(32*(S.R*S.Q)) ≤ curvedCrossing k θ S.Q x y + curvedCrossing k θ S.R y x := by
  obtain ⟨hl,hu,_,hb⟩ := Gate.active S ha.2.2.1 hρ (label_span hx hy) ht
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp (abs_pos.mp hl)
  have he := (curved_crossing S.depth ha.1.le ha.2.1 ha.2.2.1 hx hy hy').1
  have hc := (curved_crossing S.span ha.1.le (by rw [add_comm]; exact ha.2.1)
    ha.2.2.1 hy hx hx').1
  rw [show curvature k S.Q S.R = curvature k S.R S.Q by rw [curvature,curvature,add_comm]] at hc
  have hz := (curvature_small ha.1.le ha.2.1 S.span S.depth).2
  have hv : 1/2 ≤ √(1-curvature k S.R S.Q) := by
    exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ha' := mul_pos S.span S.depth
  have hp := resistance_pos ha.2.2.1 hl hu
  calc
    _ ≤ 1/2 * resistance θ S.R S.Q (x*y) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hb,mul_le_mul_of_nonneg_right hu.le hp.le,mul_pos hl hp]
    _ ≤ √(1-curvature k S.R S.Q)*resistance θ S.R S.Q (x*y) :=
      mul_le_mul_of_nonneg_right hv hp.le
    _ ≤ _ := by
      rw [resistance_split θ S.span S.depth hx' hy',mul_add]
      exact add_le_add he hc

theorem test_value (ha : admissible S k θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    test S.R S.Q ρ σ k θ (x,y) =
      Gate.cutoff (S.R*S.Q) ρ (x*y) * curvedShare k θ S.R S.Q σ x y := by
  dsimp only [test,fraction]
  rcases lt_or_ge |pinch (S.R*S.Q) (x*y)| (ρ/4) with ht | ht
  · rw [(cutoff_quiet hρ ht).eq_of_nhds, zero_mul, zero_mul, zero_div,zero_mul]
  obtain ⟨hl,hu,hp,_⟩ := Gate.active S ha.2.2.1 hρ (label_span hx hy) ht
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp (abs_pos.mp hl)
  obtain ⟨h₁,h₂⟩ := active_pair S hx hy hp
  have he := length_lower ha hρ hx hy ht
  have ha' := mul_pos S.span S.depth
  rw [(pick_near S.depth hρ hs h₁).eq_of_nhds,
    length_actual S.span S.depth ha.1.le ha.2.1 hρ hx hy hy' h₂ θ,
    length_actual S.depth S.span ha.1.le (by rw [add_comm]; exact ha.2.1)
      hρ hy hx hx' (by linarith) θ,level_eq (by positivity) he]
  unfold curvedShare flag
  simp only [hl,hu,true_and]
  split <;> ring

theorem crossing_end {R : ℝ} (he : |x| = R) (k θ y : ℝ) :
    curvedCrossing k θ R y x = 0 := by
  rw [curvedCrossing,← log_abs x,he,sub_self,intervalIntegral.integral_same]

theorem test_edge (ha : admissible S k θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| = S.R) (hy : |y| ≤ S.Q) :
    test S.R S.Q ρ σ k θ (x,y) = carriedCut S ρ (x,y) * flag σ x := by
  rw [test_value ha hρ hs hx.le hy,cut_value]
  rcases lt_or_ge |pinch (S.R*S.Q) (x*y)| (ρ/4) with ht | ht
  · rw [(cutoff_quiet hρ ht).eq_of_nhds,zero_mul,zero_mul]
  obtain ⟨hl,hu,_⟩ := Gate.active S ha.2.2.1 hρ (label_span hx.le hy) ht
  have hr := mul_pos S.span S.depth
  have he := length_lower ha hρ hx.le hy ht
  rw [crossing_end hx,add_zero] at he
  have hp := (by positivity : 0 < ρ/(32*(S.R*S.Q))).trans_le he
  unfold curvedShare flag
  rw [crossing_end hx,add_zero,div_self hp.ne']
  simp only [hl,hu,true_and]

theorem test_wall (ha : admissible S k θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| ≤ S.R) (hy : |y| = S.Q) :
    test S.R S.Q ρ σ k θ (x,y) = carriedCut S ρ (x,y) * 0 := by
  rw [test_value ha hρ hs hx hy.le]
  simp [curvedShare,crossing_end hy]

end Island

end Fusion.Transport
