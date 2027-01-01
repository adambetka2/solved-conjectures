import Improved

noncomputable section
set_option autoImplicit false
namespace YM.Band

def discriminant (a b c d : ℝ) := (a-d)^2+4*b*c
def low (a b c d : ℝ) := (a+d-Real.sqrt (discriminant a b c d))/2

theorem comparison {a b c d u v z : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (nonzero : 0 < u+v)
    (row : (a-z)*u ≤ b*v) (col : (d-z)*v ≤ c*u) :
    low a b c d ≤ z := by
  have hn : 0 ≤ discriminant a b c d := by unfold discriminant; positivity
  have he := Real.sq_sqrt hn
  have hx : |a-d| ≤ Real.sqrt (discriminant a b c d) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs,he]
    unfold discriminant
    linarith only [mul_nonneg hb hc]
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  by_contra! h
  unfold low at h
  have ha : 0 < a-z := by linarith
  have hd : 0 < d-z := by linarith
  have h1 : 0 < u := by
    rcases hu.eq_or_lt with h1|h1
    · rw [← h1] at col nonzero
      linarith only [col,mul_pos hd (show 0 < v by linarith)]
    · exact h1
  have h2 : 0 < v := by
    by_contra! he'
    linarith only [row,mul_nonpos_of_nonneg_of_nonpos hb he',mul_pos ha h1]
  have aux : (a-z)*(d-z) ≤ b*c := by
    apply le_of_mul_le_mul_right _ (mul_pos h1 h2)
    linarith only [mul_le_mul row col (mul_pos hd h2).le (mul_nonneg hb hv)]
  have hs := mul_pos (show 0 < a+d-2*z-Real.sqrt (discriminant a b c d) by linarith)
    (show 0 < a+d-2*z+Real.sqrt (discriminant a b c d) by
      linarith only [h,Real.sqrt_nonneg (discriminant a b c d)])
  have he' : Real.sqrt (discriminant a b c d)^2 = (a-d)^2+4*b*c := he
  linarith only [hs,he',aux]

theorem blocks {p r s t u v z : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (nonzero : 0 < u+v)
    (row : u ≤ z/6*u+p*u+r*v) (col : v ≤ z/9*v+s*u+t*v) :
    low (6*(1-p)) (6*r) (9*s) (9*(1-t)) ≤ z :=
  comparison (by positivity) (by positivity) hu hv nonzero
    (by linarith only [row]) (by linarith only [col])

def off (z : ℝ) := z/(72*(9-z)*(13-z))
def cost (z : ℝ) := 1/108+8/(27*(16-z))
def uniform (z : ℝ) := 24*off z-cost z

theorem neighbor {z : ℝ} (h : z ≤ 6) :
    (1/4:ℝ)*(12-9)*9/(216*(9-z)) + 3/4*(12-13)*13/(216*(13-z)) = off z := by
  have h1 : 0 < 9-z := by linarith
  have h2 : 0 < 13-z := by linarith
  unfold off
  field_simp
  ring

theorem self {z : ℝ} (h : z ≤ 6) :
    (12-16)/432+(12-16)*16/(216*(16-z)) = -cost z := by
  have h1 : 0 < 16-z := by linarith
  unfold cost
  field_simp
  ring

theorem bottom :
    off 6 = 1/252 ∧ 12*off 6-cost 6 = 11/1260 ∧ uniform 6 = 71/1260 := by
  norm_num [uniform,off,cost]

theorem control {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 6) :
    0 ≤ off z ∧ off z ≤ z/1512 ∧
    0 ≤ off 6-off z ∧ off 6-off z ≤ (6-z)/300 ∧
    cost z ≤ cost 6 ∧ cost 6-cost z ≤ (6-z)/300 := by
  have h1 : 3 ≤ 9-z := by linarith
  have h2 : 7 ≤ 13-z := by linarith
  have h3 : 10 ≤ 16-z := by linarith
  have hp : 0 < 9-z := by linarith
  have hv : 0 < 13-z := by linarith
  have hw : 0 < 16-z := by linarith
  have h4 : 21 ≤ (9-z)*(13-z) := by nlinarith
  have he : off z ≤ z/1512 := by
    unfold off
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h4 hl]
  refine ⟨by unfold off; positivity,he,by linarith [bottom.1],?_,?_,?_⟩
  · have eq : off 6-off z = (6-z)*(39-2*z)/(504*(9-z)*(13-z)) := by
      unfold off
      field_simp
      ring
    rw [eq,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_assoc (6-z)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
    nlinarith [sq_nonneg (6-z)]
  · unfold cost
    norm_num
    field_simp
    linarith
  · have eq : cost 6-cost z = 8*(6-z)/(270*(16-z)) := by
      unfold cost
      field_simp
      ring
    rw [eq]
    field_simp
    nlinarith [sq_nonneg (6-z)]

theorem norm_bound {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 6) :
    |12*off z-cost z| + 12*off z ≤ 71/1260 ∧ 71/1260-(6-z)/12 ≤ uniform z := by
  obtain ⟨_,hx,_,hk,hc,hd⟩ := control hl hu
  have hh := bottom.2.2
  unfold uniform at *
  have he : cost 6 = 7/180 := by norm_num [cost]
  constructor
  · rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  · linarith

end YM.Band

#print axioms YM.Band.comparison
#print axioms YM.Band.blocks
#print axioms YM.Band.neighbor
#print axioms YM.Band.self
#print axioms YM.Band.bottom
#print axioms YM.Band.control
#print axioms YM.Band.norm_bound
