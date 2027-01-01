module

public import CoverEntropy.CoverUpper

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff ExpanderCutoff.RevKernel

def prob (t : ℝ) (k : ℕ) := Real.exp (-t) * (t ^ k / k.factorial)
def upWeight (d : ℕ) := ((d : ℝ)-1) / d
def downWeight (d : ℕ) := 1 / (d : ℝ)

structure Envelope (d : ℕ) (t : ℝ) where
  level : ℕ → ℕ → ℝ
  price : ℝ
  boundary : ∀ k, level k 1 ≤ level (k+1) 0
  step : ∀ k n, upWeight d * level k (n+2) + downWeight d * level k n ≤ level (k+1) (n+1)
  poisson : HasSum (fun k => prob t k * level k 0) price

variable {d : ℕ} {t : ℝ}

def Envelope.add (A B : Envelope d t) : Envelope d t where
  level k n := A.level k n + B.level k n
  price := A.price + B.price
  boundary k := add_le_add (A.boundary k) (B.boundary k)
  step k n := by
    simp only [mul_add]
    linarith [A.step k n,B.step k n]
  poisson := (A.poisson.add B.poisson).congr_fun fun _ => mul_add _ _ _

theorem weight_sum (hd : 3 ≤ d) : upWeight d + downWeight d = 1 := by
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : (d : ℝ) ≠ 0 := by linarith
  unfold upWeight downWeight
  field_simp
  ring

def Envelope.constant (hd : 3 ≤ d) (t b : ℝ) : Envelope d t where
  level _ _ := b
  price := b
  boundary _ := le_rfl
  step _ _ := by rw [← add_mul,weight_sum hd,one_mul]
  poisson := by
    have hh := ((hasSum_exp_real t).mul_left (Real.exp (-t))).mul_right b
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hh
    exact hh

def Envelope.geometric (hd : 3 ≤ d) (t : ℝ) {a c L : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (h1 : a + c ≤ radialMoment d a * (1+c)) (h2 : c ≤ radialMoment d a * c) :
    Envelope d t where
  level k n := L * (a ^ n + c) * radialMoment d a ^ k
  price := L * (1+c) * Real.exp (t * (radialMoment d a - 1))
  boundary k := by
    have hm : 0 < radialMoment d a :=
      pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h1) (by positivity)
    rw [pow_one,pow_zero,pow_succ']
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL)
      (pow_pos hm k).le).trans_eq
    ring
  step k n := by
    have hm : 0 < radialMoment d a :=
      pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h1) (by positivity)
    have he : upWeight d * (a^(n+2) + c) + downWeight d * (a^n + c) ≤
        (a^(n+1) + c) * radialMoment d a := by
      have hh : upWeight d * a^(n+2) + downWeight d * a^n = a^(n+1) * radialMoment d a := by
        change _ = _ * (upWeight d * a + downWeight d / a)
        rw [pow_succ a (n+1),pow_succ a n]
        field_simp
      rw [mul_add,mul_add,add_mul]
      linarith [congrArg (· * c) (weight_sum hd)]
    rw [pow_succ']
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hL)
        (pow_pos hm k).le).trans_eq (by ring))
  poisson := by
    let m := radialMoment d a
    have hh := ((hasSum_exp_real (t*m)).mul_left (Real.exp (-t))).mul_left (L*(1+c))
    rw [← Real.exp_add,show -t+t*m = t*(m-1) by ring] at hh
    exact hh.congr_fun fun k => by unfold prob m; rw [mul_pow,pow_zero]; ring

theorem Walk.envelope (G : Walk d) (hd : 3 ≤ d) (ht : 0 ≤ t)
    (A : Envelope d t) (f : Fin G.size → ℝ) (x : Fin G.size)
    (h : ∀ n, ∑ y, G.endpoint n x y * f y ≤ A.level 0 n) :
    ∑ y, G.kernel.heatKernel t x y * f y ≤ A.price := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 ≤ upWeight d := div_nonneg (by linarith) (by linarith)
  have hv : 0 ≤ downWeight d := by unfold downWeight; positivity
  have hb (k n : ℕ) : G.score f k n x ≤ A.level k n := by
    induction k generalizing n with
    | zero => simpa [score,mixed,Matrix.one_apply,ite_mul] using h n
    | succ k ih =>
      cases n with
      | zero =>
        have he : G.score f (k+1) 0 x = G.score f k 1 x := by simp only [score,boundary]
        exact he.trans_le ((ih 1).trans (A.boundary k))
      | succ n =>
        have hh : G.score f (k+1) (n+1) x = upWeight d * G.score f k (n+2) x +
            downWeight d * G.score f k n x := by
          simp only [score,G.mixed_step hd,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
            upWeight,downWeight]
        rw [hh]
        exact (add_le_add (mul_le_mul_of_nonneg_left (ih (n+2)) hu)
          (mul_le_mul_of_nonneg_left (ih n) hv)).trans (A.step k n)
  have he : HasSum (fun k => prob t k * G.score f k 0 x)
      (∑ y, G.kernel.heatKernel t x y * f y) := by
    have hh : HasSum (fun k => ∑ y, prob t k * (G.kernel.P ^ k) x y * f y)
        (∑ y, G.kernel.heatKernel t x y * f y) :=
      hasSum_sum (f := fun y k => prob t k * (G.kernel.P ^ k) x y * f y)
        fun y _ => (G.kernel.heatKernel_poisson_hasSum t x y).mul_right (f y)
    exact hh.congr_fun fun k => by simp [score,mixed,endpoint,mul_ite,mul_sum,mul_assoc]
  exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (hb k 0) (by unfold prob; positivity)) he A.poisson

end CoverEntropy
end
