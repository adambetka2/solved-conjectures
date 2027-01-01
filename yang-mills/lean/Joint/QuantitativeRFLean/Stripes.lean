import Sweep
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Stripes
open Filter Topology

def diag (q : ℝ) (i j : ℕ) : ℝ := q^(2*((i-j)+(j-i)))

def cross (q : ℝ) (i j : ℕ) : ℝ := q^((2*i-(2*j+1))+(2*j+1-2*i))

def gramSum (f : ℕ → ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n, f i j

def Comparison (q γ D : ℝ) := ∀ n : ℕ,
    (γ+D)*(gramSum (cross q) n)^2 ≤ D*(gramSum (diag q) n)^2

theorem interpolate (q : ℝ) (i j : ℕ) :
    (1+q^2)*cross q i j = q*(diag q i j + diag q i (j+1)) := by
  unfold diag cross
  rcases le_or_gt i j with h|h
  · rw [show 2*i-(2*j+1)+(2*j+1-2*i)=2*(j-i)+1 by omega,
      show 2*((i-j)+(j-i))=2*(j-i) by omega,
      show 2*((i-(j+1))+(j+1-i))=2*(j-i)+2 by omega,pow_succ,pow_add]
    ring
  · rw [show 2*i-(2*j+1)+(2*j+1-2*i)=2*(i-(j+1))+1 by omega,
      show 2*((i-j)+(j-i))=2*(i-(j+1))+2 by omega,
      show 2*((i-(j+1))+(j+1-i))=2*(i-(j+1)) by omega,pow_succ,pow_add]
    ring

theorem row (q : ℝ) (i n : ℕ) :
    (1+q^2)*(∑ j ∈ range n, cross q i j) =
    2*q*(∑ j ∈ range n, diag q i j)+q*(diag q i n-diag q i 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih,interpolate q i n]

theorem boundary (q : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (diag q i n-diag q i 0) = q^(2*n)-1 := by
  have he (i : ℕ) (hi : i ∈ range n) :
      diag q i n-diag q i 0 = (q^(2*((n-1-i)+1)) - q^(2*i)) := by
    have := mem_range.mp hi
    unfold diag
    rw [show (i-n)+(n-i)=(n-1-i)+1 by omega]
    simp
  rw [sum_congr rfl he, sum_sub_distrib,
      sum_range_reflect (fun j => q^(2*(j+1))) n,← sum_sub_distrib]
  simpa using sum_range_sub (fun j => q^(2*j)) n

theorem identity (q : ℝ) (n : ℕ) :
    (1+q^2)*gramSum (cross q) n =
    2*q*gramSum (diag q) n+q*(q^(2*n)-1) := by
  unfold gramSum
  rw [mul_sum]
  simp_rw [row,sum_add_distrib,← mul_sum,boundary]

theorem at_least {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    (n : ℝ) ≤ gramSum (diag q) n := by
  have he (i) (hi : i ∈ range n) : 1 ≤ ∑ j ∈ range n, diag q i j := by
    have h := single_le_sum (f:=diag q i) (fun j _ => by unfold diag; positivity) hi
    simpa [diag] using h
  simpa [gramSum] using sum_le_sum he

theorem finite_time {q γ D : ℝ} (hq : 0 ≤ q) (hg : 0 < γ) (hd : 0 ≤ D)
    {n : ℕ} (h : (γ+D)*(gramSum (cross q) n)^2 ≤ D*(gramSum (diag q) n)^2) :
    (4*γ*q^2 - D*(1-q^2)^2)*(gramSum (diag q) n)^2 ≤
        4*(γ+D)*q^2*gramSum (diag q) n := by
  let A := gramSum (diag q) n
  let C := gramSum (cross q) n
  have ha : 0 ≤ A := le_trans (Nat.cast_nonneg n) (at_least hq n)
  have he : 2*q*A-q ≤ (1+q^2)*C := by
    unfold A C
    rw [identity]
    linarith only [show 0 ≤ q*q^(2*n) by positivity]
  have hc : (2*q*A)^2-4*q^2*A ≤ ((1+q^2)*C)^2 := by
    linarith only [sq_nonneg ((1+q^2)*C-2*q*A),
      mul_le_mul_of_nonneg_left he (show 0 ≤ 4*q*A by positivity)]
  change (γ+D)*C^2 ≤ D*A^2 at h
  change (4*γ*q^2 - D*(1-q^2)^2)*A^2 ≤ 4*(γ+D)*q^2*A
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ γ+D by positivity),
    mul_le_mul_of_nonneg_left h (sq_nonneg (1+q^2))]

theorem transfer {q γ D : ℝ} (hq : 0 ≤ q) (hg : 0 < γ) (hd : 0 ≤ D)
    (h : Comparison q γ D) : 4*γ*q^2 ≤ D*(1-q^2)^2 := by
  by_contra! hbad
  have hk := sub_pos.mpr hbad
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*(γ+D)*q^2)/(4*γ*q^2-D*(1-q^2)^2))
  have ha := hn.trans_le (at_least hq n)
  have hp : 0 < gramSum (diag q) n := lt_of_le_of_lt (by positivity) ha
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hk).mp ha) hp
  linarith only [hh,finite_time hq hg hd (h n)]

theorem rate {q γ D : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hg : 0 < γ) (hd : 0 ≤ D)
    (h : Comparison q γ D) : γ*q^2 ≤ D*(1-q)^2 := by
  have h1 : (1+q)^2 ≤ 4 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D*(1-q)^2 by positivity)
  linarith only [hh,transfer hq hg hd h]

theorem close {q γ D : ℝ} (n : ℕ) (a b c : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 (gramSum (diag q) n)))
    (hb : Tendsto b atTop (𝓝 (gramSum (diag q) n)))
    (hc : Tendsto c atTop (𝓝 (gramSum (cross q) n)))
    (h : ∀ᶠ t in atTop, (γ+D)*(c t)^2 ≤ D*(a t)*(b t)) :
    (γ+D)*(gramSum (cross q) n)^2 ≤ D*(gramSum (diag q) n)^2 := by
  have hh := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (hc.pow 2)) ((tendsto_const_nhds.mul ha).mul hb) h
  simpa only [sq, mul_assoc] using hh

end Stripes
end QRF

#print axioms QRF.Stripes.interpolate
#print axioms QRF.Stripes.row
#print axioms QRF.Stripes.boundary
#print axioms QRF.Stripes.identity
#print axioms QRF.Stripes.at_least
#print axioms QRF.Stripes.finite_time
#print axioms QRF.Stripes.transfer
#print axioms QRF.Stripes.rate
#print axioms QRF.Stripes.close
