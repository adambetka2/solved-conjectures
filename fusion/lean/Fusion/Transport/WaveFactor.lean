module

public import Fusion.Transport.WaveOverhead

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

def burden (d : Flight.DriveRange) (p : ℝ) : ℝ := 2+d.ν+d.ζ+|p| *d.ζ

theorem burden_pos (hd : d.valid) (p : ℝ) : 0 < burden d p := by
  have := hd.2.2.1
  have := hd.2.2.2
  unfold burden
  positivity

theorem factor_cost (hb : B.contains S k θ) (h : Tuning S.a d.β d.ω p q r b)
    (hw : |d.ω| ≤ B.Ω) (hd : d.valid) (hv : d.fits k θ v) (hs : d.e = 1)
    (he : |e| = 1) (hu : smooth U) (V : Bundle) (z : Rect S)
    (hc : price B U V ((q,r,b),((k,θ),point z)) ≤ C)
    (hi : B.l^2/2 < z.1.val*z.2.val →
      rest k θ q r b e (U (q,r,b) (k,θ)) (V (q,r,b) (k,θ)) (point z) =
        -b*gradient k (angleShift B q r b (k,θ)) (point z)*U (q,r,b) (k,θ) (point z)) :
    |factor k θ v p e (U (q,r,b) (k,θ)) (V (q,r,b) (k,θ)) z| ≤
      C*burden d p + (if z.1.val*z.2.val ≤ B.l^2/2 then d.β*C else 0) := by
  let u := U (q,r,b) (k,θ)
  let t := V (q,r,b) (k,θ)
  let g := Island.gain k θ z.1 z.2
  obtain ⟨b',w',h₁,h₂,hh⟩ := hv z
  rw [hs] at hh
  have heq : factor k θ v p e u t z = factor k θ (swirl S k θ 1 b' w') p e u t z := by
    simp only [factor,moving,advection,across,hh]
  have hg : |g| ≤ 1 := by
    rw [abs_of_pos (gain_pos hb.2.2.2.1 z)]
    exact (gain_range hb.2.2.2.1 z).2
  have h₃ := leading_cap hb h hw he U V z hc hi
  simp only [price,max_le_iff] at hc
  have h₄ : |moving k θ (swirl S k θ 1 0 d.ω) u z| ≤ C :=
    (Flight.budget_slow (P := U (q,r,b)) hb hw (hu.test _ _) z).trans hc.1
  have h₅ : |(b'-d.β)*g*run u (point z)| ≤ d.ν*C := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hg).trans h₁) hc.2.1
      (abs_nonneg _) hd.2.2.1
  have h₆ : |(w'-d.ω)*g*channel u (point z)| ≤ d.ζ*C := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hg).trans h₂) hc.2.2.1
      (abs_nonneg _) hd.2.2.2
  have h₇ : |e*p*(w'-d.ω)*g*(z.1.val^2+z.2.val^2)*t (point z)| ≤ |p| *d.ζ*C := by
    simp only [abs_mul,he,one_mul,abs_of_nonneg (by positivity : 0 ≤ z.1.val^2+z.2.val^2)]
    rw [mul_assoc (_*_*|g|)]
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hg).trans
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))) hc.2.2.2.1 (by positivity)
      (mul_nonneg (abs_nonneg _) hd.2.2.2)
  rw [heq,factor_split h k θ e b' w' (hu.test _ _)]
  refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add h₄ h₅)) h₆)) h₇)) h₃)).trans ?_
  have hC := (abs_nonneg _).trans h₄
  unfold burden
  split <;> linarith only [hC]

def envelopeCap (B : FlightBox) (C : ℝ) : ℝ := 2*C/(B.l^2/2)

def expense (d : Flight.DriveRange) (p l : ℝ) (z : Rect S) : ℝ :=
  burden d p*(z.1.val^2+z.2.val^2)+d.β*Flight.small l z

theorem expense_nonneg (hd : d.valid) (p l : ℝ) (z : Rect S) : 0 ≤ expense d p l z := by
  have hh := burden_pos hd p
  have ht := hd.2.1
  unfold expense Flight.small
  split <;> positivity

def budgeted (B : FlightBox) (q r b k θ C : ℝ) : Prop :=
  ∀ x y, |x| ≤ B.R → |y| ≤ B.Q →
    price B (first B) (second B) ((q,r,b),((k,θ),(x,y))) ≤ C ∧
    price B (second B) (first B) ((q,r,b),((k,θ),(x,y))) ≤ C

theorem far_rate (hb : B.contains S k θ) (h : Tuning S.a d.β d.ω p q r b)
    (hw : |d.ω| ≤ B.Ω) (hd : d.valid) (hv : d.fits k θ v) (hs : d.e = 1)
    (hC : 0 < C) (hc : budgeted B q r b k θ C) (t : ℝ) (z : Rect S)
    (hz : B.l^2/4 ≤ z.1.val*z.2.val) :
    |moving k θ v (response B q r b k θ p t) z| ≤ envelopeCap B C*expense d p B.l z := by
  obtain ⟨hl,hr⟩ := hc _ _ ((abs_le.mpr z.1.property).trans_eq hb.1)
    ((abs_le.mpr z.2.property).trans_eq hb.2.1)
  have h₁ := factor_cost hb h hw hd hv hs (by norm_num : |(-1:ℝ)| = 1)
    (first_smooth B) (second B) z hl (fun he => (cancel hb z he q r b).1)
  have h₂ := factor_cost hb h hw hd hv hs (by norm_num : |(1:ℝ)| = 1)
    (second_smooth B) (first B) z hr (fun he => (cancel hb z he q r b).2)
  have ht := burden_pos hd p
  have hp := B.pad
  have he : B.l^2/2 ≤ z.1.val^2+z.2.val^2 := by
    linarith only [hz,sq_nonneg (z.1.val-z.2.val)]
  have he' : 2*C ≤ envelopeCap B C*(z.1.val^2+z.2.val^2) :=
    (div_mul_cancel₀ _ (by positivity : B.l^2/2 ≠ 0)).ge.trans
      (mul_le_mul_of_nonneg_left he (by positivity))
  rw [response_rate]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans h₁)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h₂)).trans ?_
  unfold expense Flight.small
  split <;> linarith only [mul_le_mul_of_nonneg_left he' ht.le,mul_le_mul_of_nonneg_left he' hd.2.1]

end Wave

end Fusion.Transport
