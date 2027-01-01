import Price

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Response
def overlap (a b : ℝ) := a^2/b
def value (p a s : ℝ) := p/a-s
def price (a b s : ℝ) := a/b-s

theorem touching {a b : ℝ} (hb : 0 < b) (s : ℝ) :
    value (overlap a b) a s = price a b s := by
  unfold value overlap price
  field_simp

theorem pair_witness (x y : ℝ) :
    x*y^3+y*x^3-2*x^2*y^2 = x*y*(x-y)^2 := by ring

theorem moment {ι : Type} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, w i*x i^2)^2 ≤ (∑ i, w i*x i)*(∑ i, w i*x i^3) := by
  let f := fun i => Real.sqrt (w i*x i)
  let g := fun i => f i*x i
  have h (i : ι) : f i^2 = w i*x i := Real.sq_sqrt (mul_nonneg (hw i) (hx i))
  have hg (i : ι) : g i^2 = w i*x i^3 := by
    unfold g
    rw [mul_pow,h];ring
  have hm (i : ι) : f i*g i = w i*x i^2 := by
    unfold g
    rw [← mul_assoc,← sq,h];ring
  simpa only [hm,hg,h] using sum_mul_sq_le_sq_mul_sq univ f g

theorem response_derivative {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (strict : b^2 < a*c) :
    0 < ((2*a*(-b))*b-a^2*(-2*c))/b^2 := by
  apply div_pos _ (by positivity)
  linarith only [mul_pos ha (sub_pos.mpr strict)]

theorem optimization {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 < p*b/a^2-1 ↔ overlap a b < p) ∧ (p*b/a^2-1 < 0 ↔ p < overlap a b) := by
  unfold overlap
  rw [sub_pos,lt_div_iff₀ (by positivity),one_mul,div_lt_iff₀ hb,sub_neg,
      div_lt_iff₀ (by positivity),one_mul,lt_div_iff₀ hb]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem gamma_limit {u : ℝ} (hu : 0 < u) (p : ℝ) :
    overlap (u/9) (u^2/72) = 8/9 ∧ value p (u/9) 0 = 9*p/u ∧
    price (u/9) (u^2/72) 0 = 8/u := by
  unfold overlap value price
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem signal_mix {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 8/9) :
    0 ≤ 9*p/8 ∧ 9*p/8 ≤ 1 ∧ 9*p/8*(8/9) = p ∧ 9*p/8*8 = 9*p := by
  exact ⟨by linarith, by linarith, by ring, by ring⟩

theorem zero_limit {u : ℝ} (hu : 0 < u) (p : ℝ) :
    p*(u^2/72) ≤ (u/9)^2 ↔ p ≤ 8/9 := by
  rw [← le_div_iff₀ (by positivity)]
  have he := (gamma_limit hu p).1
  unfold overlap at he
  rw [he]

theorem rescale {u : ℝ} (s p a : ℝ) :
    value p (u*a) (s/u) = value p a s/u := by
  unfold value
  rw [sub_div,div_div, mul_comm a u]

theorem half_signal (u : ℝ) :
    9*(1/2)/u = 9/(2*u) := by ring

end YM.Response

#print axioms YM.Response.touching
#print axioms YM.Response.pair_witness
#print axioms YM.Response.moment
#print axioms YM.Response.response_derivative
#print axioms YM.Response.optimization
#print axioms YM.Response.gamma_limit
#print axioms YM.Response.signal_mix
#print axioms YM.Response.zero_limit
#print axioms YM.Response.rescale
#print axioms YM.Response.half_signal
