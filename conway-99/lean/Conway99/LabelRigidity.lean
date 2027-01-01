module

public import Conway99.UnitLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℂ} {x y z u v : V}

def stepValue (a b c : ℂ) : ℝ := (star b * a + star b * c - star a * b - star a * c).im

def chargeValue (a b c : ℂ) : ℝ := (1 + star a * b - (star a * b)^2 - (star a)^2 * (b * c)).re

lemma triangle_charge {a b c : ℂ} (p : star a * a = 1) (q : star b * b = 1) (r : star c * c = 1) :
    (stepValue a b c)^2 + (stepValue b c a)^2 + (stepValue c a b)^2 + (stepValue b a c)^2 +
      (stepValue c b a)^2 + (stepValue a c b)^2 =
    3 * (chargeValue a b c + chargeValue b c a + chargeValue c a b + chargeValue b a c +
      chargeValue c b a + chargeValue a c b) := by
  have k {z : ℂ} (e : star z * z = 1) : z.re^2 + z.im^2 = 1 := by
    have t := congrArg Complex.re e
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at t
    linarith
  have p := k p
  have q := k q
  have r := k r
  simp only [stepValue,chargeValue,Complex.star_def,Complex.sub_im,Complex.add_im,Complex.mul_im,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re,sq]
  linear_combination
    6 * (b.re^2 + b.re*c.re + b.im^2 + b.im*c.im + c.re^2 + c.im^2) * p +
    6 * (a.re*c.re + a.im*c.im + c.re^2 + c.im^2 + 1) * q +
    6 * (a.re*b.re + a.im*b.im + 2) * r

lemma six_sum (h : G.IsSRGWith 99 14 1 2) (g : V → V → V → ℝ) :
    6 * ∑ b : G.Dart, g b.fst b.snd (tip h b) = ∑ b : G.Dart,
      (g b.fst b.snd (tip h b) + g b.snd (tip h b) b.fst + g (tip h b) b.fst b.snd +
        g b.snd b.fst (tip h b) + g (tip h b) b.snd b.fst + g b.fst (tip h b) b.snd) := by
  let F (b : G.Dart) := g b.fst b.snd (tip h b)
  have r1 : ∑ b : G.Dart, g b.snd (tip h b) b.fst = ∑ b, F b := by
    rw [← Equiv.sum_comp (rotation h) F]
    refine sum_congr rfl fun b _ => ?_
    change _ = g b.snd (tip h b) (tip h (turn h b))
    rw [tip_turn]
  have r2 : ∑ b : G.Dart, g (tip h b) b.fst b.snd = ∑ b, F b := by
    rw [← Equiv.sum_comp (rotation h) F,← Equiv.sum_comp (rotation h) (fun b => F (rotation h b))]
    refine sum_congr rfl fun b _ => ?_
    change _ = g (turn h (turn h b)).fst (turn h (turn h b)).snd (tip h (turn h (turn h b)))
    rw [tip_turn,turn_twice]
    rfl
  have s (F : G.Dart → ℝ) : ∑ b : G.Dart, F b.symm = ∑ b, F b :=
    Equiv.sum_comp (reversal G) F
  have r3 : ∑ b : G.Dart, g b.snd b.fst (tip h b) = ∑ b, F b := by
    rw [← s F]
    refine sum_congr rfl fun b _ => ?_
    change _ = g b.snd b.fst (tip h b.symm)
    rw [tip_flip]
  have r4 : ∑ b : G.Dart, g (tip h b) b.snd b.fst = ∑ b, F b := by
    rw [← r2,← s fun b => g (tip h b) b.fst b.snd]
    refine sum_congr rfl fun b _ => ?_
    change _ = g (tip h b.symm) b.snd b.fst
    rw [tip_flip]
  have r5 : ∑ b : G.Dart, g b.fst (tip h b) b.snd = ∑ b, F b := by
    rw [← r1,← s fun b => g b.snd (tip h b) b.fst]
    refine sum_congr rfl fun b _ => ?_
    change _ = g b.fst (tip h b.symm) b.snd
    rw [tip_flip]
  simp only [sum_add_distrib,r1,r2,r3,r4,r5]
  change 6 * ∑ b, F b = ∑ b, F b + _ + _ + _ + _ + _
  ring

theorem side_zero (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (x : V) : side G f x = 0 := by
  have a := side_gap h (side_total h f)
  have b := side_square h p
  have c : ∑ b : G.Dart, (side G f b.snd - side G f b.fst)^2 =
      ∑ b : G.Dart, (stepValue (f b.fst) (f b.snd) (f (tip h b)))^2 :=
    sum_congr rfl fun b _ => by rw [side_step h p]; rfl
  have d := six_sum h fun x y z => (stepValue (f x) (f y) (f z))^2
  have e := six_sum h fun x y z => chargeValue (f x) (f y) (f z)
  have g : ∑ b : G.Dart, (stepValue (f b.fst) (f b.snd) (f (tip h b)))^2 =
      3 * ∑ b : G.Dart, chargeValue (f b.fst) (f b.snd) (f (tip h b)) := by
    have k := sum_congr (s₁ := (univ : Finset G.Dart)) rfl fun b _ =>
      triangle_charge (p.unit b.fst) (p.unit b.snd) (p.unit (tip h b))
    rw [← mul_sum,← d,← e] at k
    linarith
  change 2 * _ = ∑ b : G.Dart, chargeValue (f b.fst) (f b.snd) (f (tip h b)) at b
  rw [c,g,← b] at a
  have n : ∑ x, (side G f x)^2 = 0 := le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  have m := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp n x (mem_univ x)
  exact pow_eq_zero_iff (by norm_num) |>.mp m

theorem unit_triangle (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (a : G.Adj x y)
    (b : G.Adj x z) (c : G.Adj y z) : stepValue (f x) (f y) (f z) = 0 := by
  have s := side_step h p ⟨(x,y),a⟩
  rw [side_zero h p,side_zero h p,sub_zero] at s
  have e : tip h ⟨(x,y),a⟩ = z := mate_eq h a b c
  rw [e] at s
  exact s.symm

lemma unit_cases {a b c : ℂ} (p : star a * a = 1) (q : star b * b = 1) (r : star c * c = 1)
    (s : stepValue a b c = 0) (t : stepValue a c b = 0) :
    ((b = a ∨ b = -a) ∧ (c = a ∨ c = -a)) ∨ a + b + c = 0 := by
  let m := star a * b
  let n := star a * c
  have aa : a * star a = 1 := by rw [mul_comm]; exact p
  have eb : b = a * m := by rw [← mul_assoc,aa,one_mul]
  have ec : c = a * n := by rw [← mul_assoc,aa,one_mul]
  have mm : star m * m = 1 := by
    change star (star a * b) * (star a * b) = 1
    rw [star_mul',star_star]
    linear_combination (star b * b) * p + q
  have nn : star n * n = 1 := by
    change star (star a * c) * (star a * c) = 1
    rw [star_mul',star_star]
    linear_combination (star c * c) * p + r
  have k {z : ℂ} (e : star z * z = 1) : z.re^2 + z.im^2 = 1 := by
    have t := congrArg Complex.re e
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at t
    linarith
  have km := k mm
  have kn := k nn
  have g (m n : ℂ) : stepValue a (a * m) (a * n) = (star m + star m * n - m - n).im := by
    unfold stepValue
    congr 1
    rw [star_mul']
    linear_combination (star m + star m * n - m - n) * p
  rw [eb,ec,g] at s t
  simp only [Complex.star_def,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.conj_re,
    Complex.conj_im] at s t
  have w : n.im = -m.im := by linarith
  rw [w] at s kn
  have v : m.im * (1 + m.re + n.re) = 0 := by linear_combination -s
  rcases mul_eq_zero.mp v with v|v
  · left
    have o {z : ℂ} (i : z.re^2 + z.im^2 = 1) (j : z.im = 0) : z = 1 ∨ z = -1 := by
      rw [j] at i
      have l : (z.re - 1) * (z.re + 1) = 0 := by linear_combination i
      rcases mul_eq_zero.mp l with l|l
      · exact .inl (Complex.ext (by simpa using sub_eq_zero.mp l) (by simpa using j))
      exact .inr (Complex.ext (by simpa using eq_neg_of_add_eq_zero_left l) (by simpa using j))
    rw [eb,ec]
    refine ⟨(o km v).imp (fun e => by rw [e,mul_one]) fun e => by rw [e,mul_neg,mul_one],
      (o (z := n) (by rw [w]; exact kn) (by rw [w,v,neg_zero])).imp
        (fun e => by rw [e,mul_one]) fun e => by rw [e,mul_neg,mul_one]⟩
  right
  have e : 1 + m + n = 0 := by
    apply Complex.ext
    · simpa using v
    simp [w]
  rw [eb,ec]
  linear_combination a * e

theorem unit_label_triangle (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (a : G.Adj x y)
    (b : G.Adj x z) (c : G.Adj y z) :
    ((f y = f x ∨ f y = -f x) ∧ (f z = f x ∨ f z = -f x)) ∨ f x + f y + f z = 0 :=
  unit_cases (p.unit x) (p.unit y) (p.unit z) (unit_triangle h p a b c)
    (unit_triangle h p b a c.symm)

lemma zero_sum_cube {a b c : ℂ} (p : star a * a = 1) (q : star b * b = 1) (r : star c * c = 1)
    (s : a + b + c = 0) : a^3 = b^3 := by
  have t : star a + star b + star c = 0 := by
    have k := congrArg star s
    simpa using k
  have l : a * b + b * c + c * a = 0 := by
    linear_combination (a * b * c) * t - b * c * p - a * c * q - a * b * r
  linear_combination (a^2 - b^2) * s - (a - b) * l

theorem fifth_labels (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (t : ∀ x, (f x)^5 = 1)
    (x y : V) : f x = f y := by
  have n (x : V) : f x ≠ 0 := fun e => by have k := p.unit x; rw [e,mul_zero] at k; exact zero_ne_one k
  have e {x y : V} (a : G.Adj x y) : f y = f x := by
    obtain ⟨z,b,c⟩ := Diagonal.triangle h a
    rcases unit_label_triangle h p a b c with ⟨k|k,_⟩|k
    · exact k
    · have i := t y
      rw [k,Odd.neg_pow (by decide),t x] at i
      norm_num at i
    have i := zero_sum_cube (p.unit x) (p.unit y) (p.unit z) k
    have j : (f y)^6 = (f x)^6 := by linear_combination -((f x)^3 + (f y)^3) * i
    have l : (f y)^6 = f y := by linear_combination f y * t y
    have m : (f x)^6 = f x := by linear_combination f x * t x
    rw [l,m] at j
    exact j
  by_cases i : x = y
  · rw [i]
  by_cases a : G.Adj x y
  · exact (e a).symm
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨i,a⟩)
  exact ((e q.2.2.2.1).trans (e q.2.2.1)).symm

end Conway99.Correspondence
