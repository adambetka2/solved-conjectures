module

public import Fusion.Transport.OrbitLength

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

variable {z b p B C U V : ℝ}

private theorem normalized_odds (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hb : 0 ≤ b ∧ b ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (hl : (1-z)*b*(1-p) ≤ p*(1-b)) (hu : (1-z)*p*(1-b) ≤ b*(1-p)) :
    0 ≤ p ∧ p ≤ 1 ∧ (z = 0 → p = b) ∧
    ∀ t, 0 ≤ t → t ≤ b → (1-z)*t/(1-z*t) ≤ p ∧ p ≤ b/(1-z+z*b) := by
  refine ⟨hp.1,hp.2,?_,?_⟩
  · intro h
    subst z
    linarith only [hl,hu]
  intro t _ ht
  have ht' : 0 < 1-z*t := by linarith only [hz', mul_le_of_le_one_right hz (ht.trans hb.2)]
  have he : 0 < 1-z+z*b := by linarith only [hz', mul_nonneg hz hb.1]
  rw [div_le_iff₀ ht',le_div_iff₀ he]
  have hw : 0 ≤ 1-z+z*p := by linarith only [hz', mul_nonneg hz hp.1]
  exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_right ht hw],by linarith only [hu]⟩

private theorem compare_crossings (hz : 0 ≤ z) (hz' : z ≤ 1/4) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hL : 0 < B+C)
    (hU : √(1-z)*B ≤ U ∧ U ≤ B/√(1-z))
    (hV : √(1-z)*C ≤ V ∧ V ≤ C/√(1-z)) :
    0 ≤ U/(U+V) ∧ U/(U+V) ≤ 1 ∧ (z = 0 → U/(U+V) = B/(B+C)) ∧
      ∀ t, 0 ≤ t → t ≤ B/(B+C) →
        (1-z)*t/(1-z*t) ≤ U/(U+V) ∧ U/(U+V) ≤ B/(B+C)/(1-z+z*(B/(B+C))) := by
  have hs : 0 < 1-z := by linarith
  have hv := sqrt_pos_of_pos hs
  have hu := (mul_nonneg hv.le hB).trans hU.1
  have hw := (mul_nonneg hv.le hC).trans hV.1
  have hD : 0 < U+V := by linarith only [mul_pos hv hL,hU.1,hV.1]
  have hl := mul_le_mul hU.1 ((le_div_iff₀ hv).mp hV.2) (mul_nonneg hw hv.le) hu
  have hr := mul_le_mul hV.1 ((le_div_iff₀ hv).mp hU.2) (mul_nonneg hu hv.le) hw
  refine normalized_odds hz hz' ⟨by positivity, (div_le_one hL).mpr (le_add_of_nonneg_right hC)⟩
    ⟨by positivity,(div_le_one hD).mpr (le_add_of_nonneg_right hw)⟩ ?_ ?_
  · field_simp
    linarith only [hl,congrArg (fun q => q*B*V) (sq_sqrt hs.le)]
  · field_simp
    linarith only [hr,congrArg (fun q => q*C*U) (sq_sqrt hs.le)]

end Island

theorem curved_odds : CurvedOddsTarget := by
  intro k θ R Q x y hr hq hk hc hθ hx hy
  dsimp only
  constructor
  · exact Island.curved_crossing hq hk hc hθ hx hy
  intro σ _
  dsimp only [share,curvedShare]
  split
  · next h =>
      obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp (abs_pos.mp h.1)
      have hd := resistance_pos hθ h.1 h.2.1
      rw [resistance_split θ hr hq hx' hy'] at hd ⊢
      have he := Island.curved_crossing hr hk (by rwa [add_comm]) hθ hy hx hx'
      rw [show curvature k Q R = curvature k R Q by rw [curvature,curvature,add_comm]] at he
      obtain ⟨hz,hz'⟩ := Island.curvature_small hk hc hr hq
      obtain ⟨hp,hu,ho,ht⟩ := Island.compare_crossings hz hz' (crossing_nonneg hθ hq hy hy' x)
        (crossing_nonneg hθ hr hx hx' y) hd (Island.curved_crossing hq hk hc hθ hx hy hy') he
      exact ⟨hp,hu,fun e => ho (by simp [curvature,e]),ht⟩
  · exact ⟨le_rfl,zero_le_one,fun _ => rfl,fun t ht ht' => by rw [le_antisymm ht' ht]; simp⟩

end Fusion.Transport
