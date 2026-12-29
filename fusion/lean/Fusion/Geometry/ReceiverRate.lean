module

public import Fusion.Geometry.ReceiverTrace
public import Fusion.Geometry.ShearCap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem receiver_regular (c : Cell) (e : ℝ) : ContDiff ℝ 2 (receiver c e) := by
  by_cases h : e = 1 <;> simp only [receiver,Function.comp_def,axes,h,ite_true,ite_false,potential,Prod.fst_swap,Prod.snd_swap]
    <;> fun_prop

theorem receiver_form (c : Cell) (he : |e| = 1) :
    receiver c e = (fun _ => (reach c e)^2/2) + (-e/2) • diagonalGap +
      (-1/(2*(reach c e)^2)) • (fun z => (z.1*z.2)^2) := by
  funext z
  have hr := c.span
  have hq := c.depth
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl | rfl <;>
    norm_num [receiver,potential,Function.comp_def,reach,axes,diagonalGap] <;> field_simp <;> ring

theorem receiver_rate (k θ : ℝ) (he : |e| = 1) (z : Rect c)
    (hv : v z = swirl c k θ e b w z) :
    moving k θ v (receiver c e) z =
      -(b*gainMass k θ z) - e*(streamRate c k θ z.1 z.2/2) -
      secondCurrent k v z/(2*(reach c e)^2) := by
  have hs : ContDiff ℝ 2 (fun z : ℝ × ℝ => (z.1*z.2)^2) := (contDiff_fst.mul contDiff_snd).pow 2
  have hi := cmp_scale gap_regular (-e/2)
  have hi' : ContDiff ℝ 2 ((fun _ => (reach c e)^2/2) + (-e/2) • diagonalGap) :=
    contDiff_const.add hi
  have he' : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  rw [receiver_form _ he,moving_add k θ _ hi' (cmp_scale hs _),
    moving_add k θ _ contDiff_const hi,moving_scale _ _ _ gap_regular,
    moving_scale _ _ _ hs,moving_square,gap_run,moving_const,hv,swirl_form,gainMass]
  ring_nf
  rw [he']
  ring

theorem rate_error (ha : admissible c k θ) (hd : d.valid) (hv : d.fits k θ v) (z : Rect c) :
    |moving k θ v (receiver c d.e) z + d.β*gainMass k θ z +
      secondCurrent k v z/(2*(reach c d.e)^2)| ≤ d.ν*gainMass k θ z +
      max 2 (k^2*c.a^2+shearCap c k θ)*(z.1.val^2+z.2.val^2) := by
  obtain ⟨b,w,hb,_,h⟩ := hv z
  have hn : 0 ≤ gainMass k θ z := mul_nonneg (gain_pos ha z).le (by positivity)
  have he : moving k θ v (receiver c d.e) z + d.β*gainMass k θ z +
      secondCurrent k v z/(2*(reach c d.e)^2) =
      (d.β-b)*gainMass k θ z - d.e*(streamRate c k θ z.1 z.2/2) := by
    rw [receiver_rate _ _ hd.1 _ h]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,hd.1,one_mul,abs_of_nonneg hn,abs_sub_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right hb hn)
    (stream_sharp ha (abs_le.mpr z.1.property) (abs_le.mpr z.2.property))

theorem bias_error (ha : admissible c k θ) (hd : d.valid) (hv : d.fits k θ v) (z : Rect c) :
    -(d.ζ*gainMass k θ z) ≤ d.e*d.ω*gainMass k θ z-current k v z ∧
    d.e*d.ω*gainMass k θ z-current k v z ≤
      d.ζ*gainMass k θ z+4*(k^2*c.a^2)*(z.1.val^2+z.2.val^2) := by
  obtain ⟨b,w,_,hw,h⟩ := hv z
  have hn : 0 ≤ gainMass k θ z := mul_nonneg (gain_pos ha z).le (by positivity)
  have ht : |d.e*(d.ω-w)*gainMass k θ z| ≤ d.ζ*gainMass k θ z := by
    rw [abs_mul,abs_mul,hd.1,one_mul,abs_of_nonneg hn,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hw hn
  have he : current k v z = d.e*w*gainMass k θ z-2*k^2*c.a^2*(z.1.val+z.2.val)^2 := by
    rw [current,h,swirl_form,gainMass]
    ring
  rw [he]
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  constructor
  · linarith only [hl,show 0 ≤ k^2*c.a^2*(z.1.val+z.2.val)^2 by positivity]
  linarith only [hu,show 0 ≤ k^2*c.a^2*(z.1.val-z.2.val)^2 by positivity]

end Fusion.Geometry.Flight
