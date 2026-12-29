module

public import Fusion.Transport.RoughStream

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ : ℝ} {d : Flight.DriveRange} {v : Flow S}

variable {f g : ℝ → ℝ} {Ω ζ K : ℝ}

theorem face_grow (S : Cell) (ho : 0 ≤ Ω) (hz : 0 ≤ ζ) (K : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    facePeak S.R S.Q (Ω+ζ) K f g ≤ facePeak S.R S.Q (Ω+1) K f g*(1+ζ) := by
  have hc : IsCompact (domain S.R S.Q 0) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have he : ((0:ℝ),(0:ℝ)) ∈ Set.Icc (0:ℝ) (1/2/(S.R+S.Q)) ×ˢ Set.Icc (0:ℝ) 0 :=
    ⟨⟨le_rfl,by have := S.span; have := S.depth; positivity⟩,le_rfl,le_rfl⟩
  have hn : (domain S.R S.Q 0).Nonempty :=
    ⟨((0,0),(0,0)),he,⟨neg_nonpos.mpr S.span.le,S.span.le⟩,neg_nonpos.mpr S.depth.le,S.depth.le⟩
  have h₀ : 1 ≤ facePeak S.R S.Q (Ω+1) K f g := le_max_left _ _
  refine max_le (one_le_mul_of_one_le_of_one_le h₀ (by linarith)) (csSup_le (hn.image _) ?_)
  rintro _ ⟨z,hz',rfl⟩
  have hm : faceJet (Ω+1) K f g z ≤ facePeak S.R S.Q (Ω+1) K f g :=
    (le_csSup (hc.bddAbove_image (face_jet_continuous (Ω+1) K hf hg).continuousOn)
      (Set.mem_image_of_mem _ hz')).trans (le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  have hs (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a+(Ω+ζ)*b ≤ (a+(Ω+1)*b)*(1+ζ) := by
    linarith only [mul_nonneg ha hz,mul_nonneg (mul_nonneg ho hz) hb,hb]
  exact hs _ _ (by positivity) (abs_nonneg _)

namespace Active

variable (a : Active B F k θ d v)

include a

theorem side_cost (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hm : ∀ x y, 0 ≤ d.e*orientRate f g x y)
    (hn : ∀ z, 0 ≤ tensor f g z)
    (hz : ∀ x y, x^2+y^2 < (B.l/2)^2 → tensor f g (x,y) = 0)
    (hc : facePeak S.R S.Q (B.Ω+1) B.K f g ≤
      faceScale S.R S.Q (B.Ω+1) B.K B.l*(B.l/2)^2)
    (hi : bentInput S k (fun x y => tensor f g (x,y)) = 1) :
    1-F.output (tensor f g) ≤ faceScale S.R S.Q (B.Ω+1) B.K B.l * (1+d.ζ)*F.weighted := by
  let c := faceScale S.R S.Q (B.Ω+1) B.K B.l
  have hu := tensor_smooth hf hg
  have hζ := a.valid.2.2.2
  have hp : 0 < c := face_scale_pos _ _ _ _ B.pad
  have hh (z : Rect S) : -(c*(1+d.ζ))*(z.1.val^2+z.2.val^2) ≤ moving k θ v (tensor f g) z := by
    rcases lt_or_ge (z.1.val^2+z.2.val^2) ((B.l/2)^2) with h | h
    · refine (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)).trans
        (moving_floor a.adm _ hu z ?_)
      exact Filter.Eventually.of_forall fun x => (hz _ _ h).le.trans (hn x)
    obtain ⟨b,w,hb,_,hw,hv⟩ := a.witness z
    have hg' := face_grow S B.drive hζ B.K hf hg
    have hh := face_gradient hf hg a.adm a.box.2.2.1 a.valid.1 ((half_pos a.positive).le.trans hb)
      ((Flight.net_bound hw).trans (add_le_add a.drive le_rfl)) hm z
    rw [hv,neg_mul,mul_right_comm c]
    exact (neg_le_neg (hg'.trans (mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left h hp.le)) (by positivity)))).trans hh
  obtain ⟨hj,ho⟩ := a.steady (tensor f g) hu
  have he := integral_mono (F.weighted_integrable.const_mul _) hj hh
  rw [integral_const_mul] at he
  change -(c*(1+d.ζ))*F.weighted ≤ _ at he
  rw [hi] at ho
  change _ ≤ c*(1+d.ζ)*F.weighted
  linarith only [he,ho]

theorem face :
    d.β*(1-F.leader d.e) ≤ faceScale B.R B.Q (B.Ω+1) B.K B.l*streamCap B*(1+d.ζ) := by
  have hl := B.pad
  have hx := leading_output hl F
  have hy := pad_forward hl a.box.2.2.2.2.2
  have h₀ : 1-F.leader d.e ≤ faceScale S.R S.Q (B.Ω+1) B.K B.l*(1+d.ζ)*F.weighted := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp a.valid.1 with h | h
    · rw [Flux.leader,ite_eq_left h]
      refine (sub_le_sub_left hx.1 _).trans (a.side_cost (leading_smooth B.l) (inner_smooth S.Q B.l)
        (fun x y => by rw [h,one_mul]; exact forward_rate _ hl x y)
        (fun z => mul_nonneg (leading_bound _ _).1 (inner_bound _ _ _).1) ?_ ?_ hy.1)
      · intro x y he
        have hh : x < B.l/2 := by nlinarith only [he,hl,sq_nonneg y]
        rw [tensor,(leading_flat hl hh).1,zero_mul]
      · rw [faceScale,div_mul_cancel₀ _ (by positivity)]
        exact le_max_left _ _
    · rw [Flux.leader,ite_eq_right (show d.e ≠ 1 by rw [h]; norm_num)]
      refine (sub_le_sub_left hx.2 _).trans (a.side_cost (inner_smooth S.R B.l) (leading_smooth B.l)
        (fun x y => by rw [h,neg_one_mul]; exact neg_nonneg.mpr (upward_rate _ hl x y))
        (fun z => mul_nonneg (inner_bound _ _ _).1 (leading_bound _ _).1) ?_ ?_ hy.2)
      · intro x y he
        have hh : y < B.l/2 := by nlinarith only [he,hl,sq_nonneg x]
        rw [tensor,(leading_flat hl hh).1,mul_zero]
      · rw [faceScale,div_mul_cancel₀ _ (by positivity)]
        exact le_max_right _ _
  have hp := face_scale_pos B.R B.Q (B.Ω+1) B.K hl
  have hz := a.valid.2.2.2
  refine (mul_le_mul_of_nonneg_left h₀ a.positive.le).trans ?_
  rw [a.box.1,a.box.2.1,mul_left_comm,mul_right_comm _ (streamCap B)]
  exact mul_le_mul_of_nonneg_left a.weighted (by positivity)

end Active

end Wave

end Fusion.Transport
