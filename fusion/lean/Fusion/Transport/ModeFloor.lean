module

public import Fusion.Transport.ModeMean
public import Fusion.Transport.SourceTail
public import Fusion.Transport.SlabFloor
public import Fusion.Geometry.SignalAction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}

theorem focused.width (h : focused S k z) : 0 < S.w := S.width.trans_le h.1

theorem fold_pos (w P : ℝ) : 0 < fold w P := by unfold fold; positivity

theorem fold_le (w P : ℝ) : fold w P ≤ 1 :=
  div_le_self zero_le_one (le_max_left _ _)

theorem fold_radius (hw : 0 < w) (hp : 0 < P) : P*(w*fold w P)^2 ≤ 1 := by
  have hh : w*√P*fold w P ≤ 1 := by
    rw [fold,abs_of_pos hp,← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (le_max_right _ _)
  have he := fold_pos w P
  have h := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,one_pow] at h
  convert h using 1
  ring

theorem focused.plateau (h : focused S k z) (P : ℝ) :
    fold S.w P/32 ≤ S.incident (slab S (S.w*fold S.w P/4) z) := by
  have hw := h.width
  have hr := fold_pos S.w P
  have ht : ∀ t ∈ Icc (1-1/2:ℝ) 1, |z-S.d| ≤ S.w+S.b*t^S.p := by
    intro t ht
    refine h.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith [ht.1] : 1/2 ≤ t) _) S.width.le))
  have ha := tail_floor h.1 (mul_pos hw hr) (mul_le_of_le_one_right hw.le (fold_le _ _))
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) ht
  exact le_trans (le_of_eq (by field_simp; ring)) ha

theorem extent_lead (hb : B.contains S k θ) (hx : |x-S.d| ≤ S.w+S.b) :
    B.R*B.l/2 ≤ extent B 1 (pose S k) x := by
  obtain ⟨hl,hr,hd,hq⟩ := hb.2.2.2.2.2 x hx
  simpa only [extent,Dispersion.axesBox,ite_true,pivot,Flight.axes,
    location_eq S hb.2.2.2.1.1,Flight.potential] using
    (Flight.wedge B.span hl (hr.trans_eq hb.1) hd (hq.trans_eq hb.2.1)).1

theorem focused.near (h : focused S k z) (hk : 0 < k) (hm : 0 < S.m) (hs : S.m ≤ 1)
    (hp : 0 < P) (hx : |x-z| ≤ S.w*fold S.w P/2) :
    |P*(sampleLabel S k x-sampleLabel S k z)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := label_quadratic hk hm hs z x
  rw [h.2.2,zero_mul,zero_sub] at hl hu
  have ha : |sampleLabel S k x-sampleLabel S k z| ≤ (x-z)^2 :=
    abs_le.mpr ⟨hl,hu.trans ((neg_nonpos.mpr (by positivity)).trans (sq_nonneg _))⟩
  have hh : |x-z| ≤ S.w*fold S.w P := by linarith only [hx,abs_nonneg (x-z)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (ha.trans he) hp.le).trans (fold_radius h.width hp)


def meanFloor (B : FlightBox) := B.R*B.l/256

theorem meanFloor_pos (B : FlightBox) : 0 < meanFloor B :=
  div_pos (mul_pos B.span B.pad) (by norm_num)

theorem focused.mean (h : focused S k z) (hb : B.contains S k θ) (hm : 0 < S.m)
    (hs : S.m ≤ 1) (hp : 0 < P) :
    meanFloor B*fold S.w P ≤ ∫ v in (0:ℝ)..1, density B S k z P v := by
  have ha := B.span
  have hd := B.pad
  have hc := fold_pos S.w P
  have hw := h.width
  rw [(density_mean B S k z P).2]
  have hl : 0 < B.R*B.l/8 := by positivity
  have hn : ∀ x, |x-S.d| ≤ S.w+S.b → 0 ≤ kernelMean B S k z P x :=
    fun x hx => mul_nonneg (le_trans (by positivity) (extent_lead hb hx)) (taper_pos _)
  have he := slab_compare (z := z) hl (mul_pos hw hc) (kernelMean_cont B S k z P) hn
    (fun x hx hh => le_trans (le_of_eq (by ring))
      (mul_le_mul (extent_lead hb hx) (taper_close (h.near hb.2.2.2.1.1 hm hs hp hh))
        (by norm_num) ((by positivity : 0 ≤ B.R*B.l/2).trans (extent_lead hb hx))))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (h.plateau P) hl.le).trans he)
  unfold meanFloor
  ring

end Angular

end Fusion.Transport
