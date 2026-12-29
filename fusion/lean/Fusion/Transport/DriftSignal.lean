module

public import Fusion.Transport.DriftProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

variable {S : Cell} {F G : Flux S} {k θ ω η ν : ℝ} {v w : Flow S}

namespace Island

theorem transverse_error (hv : transverse (v-crossed S k θ ω) η) (z : Rect S) :
    |across v z - ω*gain k θ z.1 z.2*(z.1.val^2+z.2.val^2)| ≤ η*(z.1.val^2+z.2.val^2) := by
  have he := hv.2 z
  simp only [across,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,crossed_form] at he ⊢
  convert he using 2
  ring

theorem transverse_sum (ha : admissible S k θ) (hv : transverse (v-crossed S k θ ω) η) :
    transverse v (|ω|+η) := by
  refine ⟨add_nonneg (abs_nonneg _) hv.1,fun z => ?_⟩
  let t := ω*gain k θ z.1 z.2*(z.1.val^2+z.2.val^2)
  have he : |t| ≤ |ω| * (z.1.val^2+z.2.val^2) := by
    unfold t
    rw [abs_mul,abs_mul,abs_of_pos (gain_pos ha z),abs_of_nonneg (by positivity :
      0 ≤ z.1.val^2+z.2.val^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (gain_range ha z).2) (by positivity)
  have hh := (abs_add_le (across v z - t) t).trans (add_le_add (transverse_error hv z) he)
  rw [sub_add_cancel,← add_mul,add_comm η] at hh
  exact hh

theorem projected_pair (ha : admissible S k θ) (ho : 0 ≤ ω)
    (hv : transverse (v-crossed S k θ ω) η) (hw : transverse (w-crossed S k θ (-ω)) η)
    (z : Rect S) :
    let s := z.1.val^2+z.2.val^2
    let g := ω*S.minimumGain k θ-η
    (g-4*(k^2*S.a^2))*s ≤ current k v z ∧ current k w z ≤ -g*s := by
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gain_range ha z).1 ho)
    (by positivity : 0 ≤ z.1.val^2+z.2.val^2)
  have hp := (abs_le.mp (transverse_error hv z)).1
  have hm := (abs_le.mp (transverse_error hw z)).2
  have hd : (z.1.val+z.2.val)^2 ≤ 2*(z.1.val^2+z.2.val^2) := by
    linarith only [sq_nonneg (z.1.val-z.2.val)]
  dsimp only [current,Cell.minimumGain]
  unfold across at hp hm
  constructor
  · linarith only [he,hp,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ k^2*S.a^2)]
  · linarith only [he,hm,show 0 ≤ k^2*S.a^2*(z.1.val+z.2.val)^2 by positivity]

end Island

theorem Flux.projected_pair (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (ho : 0 ≤ ω) (hv : Island.transverse (v-crossed S k θ ω) η)
    (hw : Island.transverse (w-crossed S k θ (-ω)) η) :
    let g := ω*S.minimumGain k θ-η
    (g-4*(k^2*S.a^2))*F.weighted + g*G.weighted ≤ 2*F.contrast G := by
  have hp := transverse_sum ha hv
  have hm := transverse_sum ha hw
  have he := Island.projected_pair ha ho hv hw
  have hl := (F.moment_bracket hF fun z => ⟨(he z).1,(current_interval k hp z).2⟩).1
  have hu := (G.moment_bracket hG fun z => ⟨(current_interval k hm z).1,(he z).2⟩).2
  dsimp only [contrast]
  linarith only [hl,hu]

theorem Flux.projected_floor (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (ho : 0 ≤ ω) (hv : Island.transverse (v-crossed S k θ ω) η)
    (hw : Island.transverse (w-crossed S k θ (-ω)) η) (hp : limited v ν) (hm : limited w ν)
    (hg : 4*(k^2*S.a^2) ≤ ω*S.minimumGain k θ-η) :
    (ω*S.minimumGain k θ-η-2*(k^2*S.a^2))*S.insetMean k ≤ capacity S ν*F.contrast G := by
  have he := F.projected_pair ha hF hG ho hv hw
  have hl := F.moving_lower ha hp hF
  have hr := G.moving_lower ha hm hG
  have hg' := (le_trans (by positivity) hg)
  have hc := capacity_positive S hp.1
  rw [mul_comm (capacity S ν),← div_le_iff₀ hc,mul_div_assoc]
  change (ω*S.minimumGain k θ-η-2*(k^2*S.a^2))*S.exposureFloor k ν ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hg),
    mul_le_mul_of_nonneg_left hr hg']

end Fusion.Transport
