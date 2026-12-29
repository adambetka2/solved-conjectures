module

public import Fusion.Geometry.OffsetField
public import Fusion.Transport.EdgeSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.CoilLine

open Set Real Transport

variable {X : CoilLine} {S : Section} {D : Hardware} {k ξ u : ℝ} {c : Cell}

theorem slope_law (hk : 0 < k) (hc : D.bendMatch S (X.normal S ξ) (X.tangent S ξ) u c)
    (z : ℝ) :
    deriv (Island.sampleLabel c k) (c.d + z) = X.slope S k z + (1 + S.M) * (u - ξ) := by
  obtain ⟨_,_,_,_,_,_,hd,he,hm⟩ := hc
  rw [(Island.sample_first c hk _).deriv,hm]
  rw [(X.displacement S ξ).1] at hd
  rw [(X.displacement S ξ).2] at he
  have ha : c.d + z + c.sourceY (c.d + z) =
      X.baseX S + X.baseY S + (1 - S.M) * z := by
    unfold Cell.sourceY
    rw [hd,he,hm]
    ring
  have hb : c.d + z - c.sourceY (c.d + z) =
      X.baseX S - X.baseY S + (1 + S.M) * z - 2 * (u - ξ) := by
    unfold Cell.sourceY
    rw [hd,he,hm]
    ring
  rw [ha,hb,slope,wave]
  field_simp
  ring

theorem endpoints (hk : 0 < k)
    (hc : D.bendMatch S (X.normal S ξ) (X.tangent S ξ) u c) :
    let f := X.radius S D.P k
    let t := X.offset S D.P k
    let r := D.P.w + D.P.b
    let j := deriv (Island.sampleLabel c k)
    j (c.d - r) = (1 + S.M) * (u - ξ - t + f) ∧
    j (c.d + r) = (1 + S.M) * (u - ξ - t - f) := by
  have hm := S.nonneg
  dsimp only
  rw [sub_eq_add_neg, slope_law hk hc, slope_law hk hc]
  unfold offset radius
  constructor <;> field_simp <;> ring

theorem radius_bounds (hm : 0 < S.M) (hk : 0 < k)
    (hc : D.bendMatch S (X.normal S ξ) (X.tangent S ξ) u c) :
    let r := D.P.w + D.P.b
    2 * S.M * r / (1 + S.M) ≤ X.radius S D.P k ∧ X.radius S D.P k ≤ 2 * r / (1 + S.M) := by
  let r := D.P.w + D.P.b
  have hr : 0 < r := add_pos_of_nonneg_of_pos D.P.thickness D.P.width
  have he := hc.2.2.2.2.2.2.2.2
  have hb := Island.slope_drop (S := c) hk (he ▸ hm) (he ▸ S.small.le)
    (show c.d - r ≤ c.d + r by linarith)
  unfold r at hb
  obtain ⟨h₁,h₂⟩ := endpoints hk hc
  rw [h₁,h₂,he] at hb
  dsimp only
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith only [hb.1,hb.2]

end Fusion.Geometry.CoilLine
