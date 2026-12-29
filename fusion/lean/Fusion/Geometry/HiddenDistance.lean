module

public import Fusion.Geometry.HiddenPower
public import Fusion.Geometry.ShiftControl

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

theorem Pair.hidden (hp : Pair B F G k θ e β ω ω' C) (hc : B.contains c k θ)
    (hb : threshold B ≤ β) :
    (off F e).distance (off G e) ≤ multiplier B (2*leakage B)*obscurity B c β ω ω' := by
  obtain ⟨_,hl,ht⟩ := decay_pos B
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f,hf,hi⟩ := (off F e).distance_score (off G e) hε
  rw [off_score,off_score] at hi
  refine hi.trans (add_le_add ((le_abs_self _).trans ?_) le_rfl)
  let s := exp (-decay B*β/2)
  have he : s^2 = exp (-decay B*β) := by
    unfold s
    rw [sq,← exp_add]
    congr 1
    ring
  change _ ≤ multiplier B (2*leakage B)*(s*min 1 (ratio c β ω ω'))
  rw [← mul_assoc]
  refine hp.control (ht.trans_le hb) _ (by positivity) (exp_pos _).le ?_
  rw [he,two_mul,add_mul]
  exact add_le_add (mask_power hp.left hc hb hf) (mask_power hp.right hc hb hf)

end Fusion.Geometry.Beam
