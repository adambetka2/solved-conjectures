module

public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open scoped Classical NNReal

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {t x y : Γ} {m n : ℕ}

def scaledFinite (t x : Γ) := ∃ k : ℕ, t^k ≤ x

def cutSet (t x : Γ) : Set ℝ :=
  {z | ∃ i j : ℕ, 0 < j ∧ x^j ≤ t^i ∧ z = (i:ℝ) / j}

def cutOrder (t x : Γ) : ℝ := sSup (cutSet t x)

lemma cut_nonempty (hx : x ≤ 1) : (cutSet t x).Nonempty :=
  ⟨0,0,1,by decide,by simpa using hx,by simp⟩

lemma cut_upper (ht : 0 < t) (ht' : t < 1) (hn : 0 < n) (hu : t^m ≤ x^n) :
    (m:ℝ) / n ∈ upperBounds (cutSet t x) := by
  rintro _ ⟨i,j,hj,hij,rfl⟩
  have hh : t ^ (m*j) ≤ t ^ (i*n) := by
    rw [pow_mul,pow_mul]
    exact (pow_le_pow_left₀ zero_le hu j).trans (by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; exact pow_le_pow_left₀ zero_le hij n)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (pow_le_pow_iff_right_of_lt_one₀ ht ht').mp hh

lemma cut_bounded (ht : 0 < t) (ht' : t < 1) (hx : scaledFinite t x) :
    BddAbove (cutSet t x) := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨_,cut_upper ht ht' (n := 1) (m := k) (by decide) (by simpa using hk)⟩

lemma cut_le (ht : 0 < t) (ht' : t < 1) (hx : x ≤ 1) (hn : 0 < n)
    (hu : t^m ≤ x^n) : cutOrder t x * n ≤ m :=
  (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp
    (csSup_le (cut_nonempty hx) (cut_upper ht ht' hn hu))

lemma le_cut (ht : 0 < t) (ht' : t < 1) (hx : scaledFinite t x) (hn : 0 < n)
    (hl : x^n ≤ t^m) : (m:ℝ) ≤ cutOrder t x * n :=
  (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp
    (le_csSup (cut_bounded ht ht' hx) ⟨m,n,hn,hl,rfl⟩)

lemma order_interval (ht : 0 < t) (ht' : t < 1) (hx : x ≤ 1)
    (hf : scaledFinite t x) (n : ℕ) :
    ∃ k : ℕ, x^n ≤ t^k ∧ t^(k+1) ≤ x^n := by
  obtain ⟨m,hm⟩ := hf
  have hh : ∃ k : ℕ, t^k < x^n := by
    refine ⟨m*n+1,lt_of_lt_of_le ?_ (pow_le_pow_left₀ zero_le hm n)⟩
    rw [← pow_mul,← not_le,pow_le_pow_iff_right_of_lt_one₀ ht ht']
    omega
  have hp := Nat.find_spec hh
  cases h : Nat.find hh with
  | zero =>
    rw [h,pow_zero] at hp
    exact False.elim (hp.not_ge (pow_le_one₀ zero_le hx))
  | succ k =>
    rw [h] at hp
    exact ⟨k,le_of_not_gt (Nat.find_min hh (by omega)),hp.le⟩

lemma scaledFinite.mul (hf : scaledFinite t x) (hg : scaledFinite t y) : scaledFinite t (x*y) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,by rw [pow_add]; exact mul_le_mul hi hj zero_le zero_le⟩

lemma scaledFinite.mono (hf : scaledFinite t x) (hl : x ≤ y) : scaledFinite t y := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i,hi.trans hl⟩

lemma length_compare {u v : ℝ} (h : ∀ n : ℕ, 0 < n → u*n ≤ v*n+2) : u ≤ v := by
  by_contra! h'
  have hv := sub_pos.mpr h'
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (u-v))
  have he := (div_lt_iff₀ hv).mp hn
  have hn' : 0 < n := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2 / (u-v)) hn)
  linarith [h n hn']

lemma cut_product (ht : 0 < t) (ht' : t < 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hf : scaledFinite t x) (hg : scaledFinite t y) :
    cutOrder t (x*y) = cutOrder t x + cutOrder t y := by
  have he (n : ℕ) (hn : 0 < n) :
      cutOrder t (x*y)*n ≤ (cutOrder t x + cutOrder t y)*n + 2 ∧
      (cutOrder t x + cutOrder t y)*n ≤ cutOrder t (x*y)*n+2 := by
    obtain ⟨i,hi,hi'⟩ := order_interval ht ht' hx hf n
    obtain ⟨j,hj,hj'⟩ := order_interval ht ht' hy hg n
    have hu := cut_le ht ht' ((mul_le_of_le_one_left zero_le hx).trans hy) hn (m := i+1+(j+1))
      (by rw [mul_pow,pow_add]; exact mul_le_mul hi' hj' zero_le zero_le)
    have hl := le_cut ht ht' (hf.mul hg) hn (m := i+j)
      (by rw [mul_pow,pow_add]; exact mul_le_mul hi hj zero_le zero_le)
    have hu' := cut_le ht ht' hx hn hi'
    have hv' := cut_le ht ht' hy hn hj'
    push_cast at *
    constructor <;> linarith [le_cut ht ht' hf hn hi,le_cut ht ht' hg hn hj]
  exact le_antisymm (length_compare fun n hn => (he n hn).1)
    (length_compare fun n hn => (he n hn).2)

lemma cut_mono (ht : 0 < t) (ht' : t < 1) (hy : y ≤ 1)
    (hf : scaledFinite t x) (hl : x ≤ y) : cutOrder t y ≤ cutOrder t x := by
  apply csSup_le_csSup (cut_bounded ht ht' hf) (cut_nonempty hy)
  rintro z ⟨i,j,hj,hij,hz⟩
  exact ⟨i,j,hj,(pow_le_pow_left₀ zero_le hl j).trans hij,hz⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
