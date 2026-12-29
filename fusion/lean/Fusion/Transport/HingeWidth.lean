module

public import Fusion.Transport.HingeNoise
public import Fusion.Transport.TiltGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {v : Flow S} {k θ β Ω R Q K ρ l x y ε : ℝ}

def insetCap (R Q : ℝ) : ℝ := R^4*Q^4

def insetSlope (R Q : ℝ) : ℝ := 4*(R^2*Q^4+Q^2*R^4)

def insetCharge (R Q Ω K : ℝ) : ℝ :=
  let J := max (R^2) (Q^2)
  (17+4*(1+Ω))*R^2*Q^2*J+K^2*(13*J^2+2*R^2*Q^2)

def smoothing (R Q Ω K : ℝ) : ℝ :=
  min (1/(8*K*insetCap R Q*insetSlope R Q))
    (1/(4*√(insetCap R Q^3*insetCharge R Q Ω K)))

def thickening (S : Cell) (ρ ε : ℝ) : Test := fun z => ε+ρ*(inset S z)^2

theorem inset_positive (hr : 0 < R) (hq : 0 < Q) (ho : 0 ≤ Ω) (K : ℝ) :
    0 < insetCap R Q ∧ 0 < insetSlope R Q ∧ 0 < insetCharge R Q Ω K := by
  unfold insetCap insetSlope insetCharge
  refine ⟨by positivity,by positivity,?_⟩
  dsimp only
  positivity

theorem smoothing_pos (hr : 0 < R) (hq : 0 < Q) (ho : 0 ≤ Ω) (hk : 0 < K) :
    0 < smoothing R Q Ω K := by
  obtain ⟨hl,hu,hh⟩ := inset_positive hr hq ho K
  unfold smoothing
  positivity

theorem smoothing_budget (ha : S.a ≤ K) (ho : 0 ≤ Ω) (hb : 1 ≤ β) :
    let ρ := smoothing S.R S.Q Ω K*S.a/√β
    0 < ρ ∧ 8*ρ*insetCap S.R S.Q*insetSlope S.R S.Q ≤ 1 ∧
      16*ρ^2*(insetCap S.R S.Q)^3*capacity S (β+Ω) ≤ S.a^2 := by
  let I := insetCap S.R S.Q
  let D := insetSlope S.R S.Q
  let Z := insetCharge S.R S.Q Ω K
  let C := smoothing S.R S.Q Ω K
  have hk := S.layer.trans_le ha
  have ht := zero_lt_one.trans_le hb
  obtain ⟨hi,hd,hz⟩ := inset_positive S.span S.depth ho K
  have hc : 0 < C := smoothing_pos S.span S.depth ho hk
  have h₁ : C*(8*K*I*D) ≤ 1 :=
    (le_div_iff₀ (by unfold I D; positivity)).mp (min_le_left _ _)
  have h₂ : C*(4*√(I^3*Z)) ≤ 1 :=
    (le_div_iff₀ (by unfold I Z; positivity)).mp (min_le_right _ _)
  have h₃ : capacity S (β+Ω) ≤ β*Z := by
    let J := max (S.R^2) (S.Q^2)
    have h₃' : 17+4*(β+Ω) ≤ β*(17+4*(1+Ω)) := by
      linarith only [hb,mul_le_mul_of_nonneg_right hb ho]
    have h₄' : S.a^2 ≤ β*K^2 := (pow_le_pow_left₀ S.layer.le ha 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hb)
    change (17+4*(β+Ω))*S.R^2*S.Q^2*J+S.a^2*(13*J^2+2*S.R^2*S.Q^2) ≤
      β*((17+4*(1+Ω))*S.R^2*S.Q^2*J+K^2*(13*J^2+2*S.R^2*S.Q^2))
    unfold J
    linarith only [mul_le_mul_of_nonneg_right h₃'
      (by positivity : 0 ≤ S.R^2*S.Q^2*max (S.R^2) (S.Q^2)),
      mul_le_mul_of_nonneg_right h₄' (by positivity :
      0 ≤ 13*max (S.R^2) (S.Q^2)^2+2*S.R^2*S.Q^2)]
  have hw : 0 < S.a := S.layer
  intro ρ
  have hi' : 0 < I := hi
  have hd' : 0 < D := hd
  have hz' : 0 < Z := hz
  have hr : 0 < ρ := div_pos (mul_pos hc hw) (sqrt_pos_of_pos ht)
  refine ⟨hr,?_,?_⟩
  · have hh : ρ ≤ C*K := (div_le_self (mul_pos hc hw).le (Real.one_le_sqrt.mpr hb)).trans
      (mul_le_mul_of_nonneg_left ha hc.le)
    change 8*ρ*I*D ≤ 1
    linarith only [h₁,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ I*D)]
  have he := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),one_pow] at he
  have hf : ρ^2*β = C^2*S.a^2 := by
    change (C*S.a/√β)^2*β = _
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le,div_mul_cancel₀ _ ht.ne']
  change 16*ρ^2*I^3*capacity S (β+Ω) ≤ _
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 16*ρ^2*I^3)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg S.a),
    congrArg (fun x => x*I^3*Z) hf]

theorem thick_smooth (S : Cell) (ρ ε : ℝ) : ContDiff ℝ 2 (thickening S ρ ε) :=
  contDiff_const.add (contDiff_const.mul ((inset_smooth S).pow 2))

theorem thick_pos (S : Cell) (hp : 0 < ρ) (he : 0 < ε) (z : ℝ × ℝ) :
    0 < thickening S ρ ε z := by unfold thickening; positivity

theorem inset_range (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    0 ≤ inset S (x,y) ∧ inset S (x,y) ≤ insetCap S.R S.Q :=
  ⟨mul_nonneg (pad_range hx).1 (pad_range hy).1,
    mul_le_mul (pad_range hx).2 (pad_range hy).2 (pad_range hy).1 (by positivity)⟩

theorem thick_source (hl : 0 < l) (hp : 0 < ρ) (he : 0 < ε)
    (hx : l ≤ x) (hx' : x+l ≤ S.R) (hy : l ≤ y) (hy' : y+l ≤ S.Q) :
    ρ*l^16 ≤ thickening S ρ ε (x,y) := by
  have hw {X R : ℝ} (h : l ≤ X) (h' : X+l ≤ R) : l^4 ≤ pad R X := by
    unfold pad
    linarith only [pow_le_pow_left₀ (add_nonneg (hl.le.trans h) hl.le) h' 4,
      mul_nonneg (pow_nonneg (hl.le.trans h) 3) hl.le,mul_nonneg (sq_nonneg X) (sq_nonneg l),
      mul_nonneg (hl.le.trans h) (pow_nonneg hl.le 3)]
  have h₁ := hw hx hx'
  have h₂ := hw hy hy'
  have hi : l^4*l^4 ≤ inset S (x,y) :=
    mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ l^4).trans h₁)
  rw [show (16:ℕ) = (4+4)*2 from rfl,pow_mul,pow_add]
  exact le_add_of_nonneg_of_le he.le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi 2) hp.le)

end Island

end Fusion.Transport
