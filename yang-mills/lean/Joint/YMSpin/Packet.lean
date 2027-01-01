import Polar
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Packet

variable {ι J E : Type} [Fintype ι] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translated (h : J → ℝ) (err : ι → E) (shift : J → ι ≃ ι) :
    ∑ i, ‖∑ j, h j • err (shift j i)‖ ≤ (∑ j, |h j|)*(∑ i, ‖err i‖) := by
  calc
    _ ≤ ∑ i, ∑ j, ‖h j • err (shift j i)‖ := sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      rw [sum_comm,sum_mul]
      simp_rw [norm_smul,Real.norm_eq_abs,← mul_sum]
      exact sum_congr rfl fun j _ =>
        congrArg (fun x => |h j| * x) ((shift j).sum_comp (fun i => ‖err i‖))

omit [NormedSpace ℝ E] in
theorem per_site (err : ι → E) {ε : ℝ} (he : 0 ≤ ε)
    (bound : ∑ i, ‖err i‖^2 ≤ Fintype.card ι * ε^2) :
    ∑ i, ‖err i‖ ≤ Fintype.card ι * ε := by
  have hh : (∑ i, ‖err i‖)^2 ≤ (Fintype.card ι:ℝ)*∑ i, ‖err i‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖err i‖)
  refine le_of_sq_le_sq (hh.trans ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

theorem smear (h : J → ℝ) (err : ι → E) (shift : J → ι ≃ ι)
    {ε : ℝ} (he : 0 ≤ ε) (bound : ∑ i, ‖err i‖^2 ≤ Fintype.card ι * ε^2) :
    ∑ i, ‖∑ j, h j • err (shift j i)‖ ≤ (∑ j, |h j|)* (Fintype.card ι * ε) :=
  (translated h err shift).trans
    (mul_le_mul_of_nonneg_left (per_site err he bound) (by positivity))

theorem gaussian :
    1/20 < (1-Real.exp (-2))/2-(Real.exp (-(1/2)))^2 := by
  have hu : Real.exp (-1) ≤ 3/8 := by
    have hh := Real.exp_bound (show |(-1:ℝ)| ≤ 1 by norm_num) (n:=6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith only [(abs_le.mp hh).2]
  rw [show (-2:ℝ) = -1 + -1 by norm_num,Real.exp_add,
      sq,← Real.exp_add (-(1/2)) (-(1/2)),show (-(1/2):ℝ)+ -(1/2) = -1 by norm_num]
  nlinarith [Real.exp_pos (-1)]

theorem variance_loss {m z p q : ℝ} (hm : |m| ≤ 1) (hp : |p| ≤ 1) :
    (p^2-m^2)+(z-q) ≥ -2*|p-m|-|z-q| := by
  have hh : |p+m| ≤ 2 := (abs_add_le p m).trans (by linarith)
  have he : |(p-m)*(p+m)| ≤ |p-m| * 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  linarith only [(abs_le.mp he).1,neg_abs_le (z-q)]

theorem variance {m z : ι → ℝ} {p q : ℝ}
    (hm : ∀ i, |m i| ≤ 1) (hp : |p| ≤ 1) (hv : 1/20 ≤ q-p^2)
    (h1 : ∑ i, |p-m i| ≤ Fintype.card ι/100)
    (h2 : ∑ i, |z i-q| ≤ Fintype.card ι/100) :
    Fintype.card ι/50 ≤ ∑ i, (z i-(m i)^2) := by
  have h : ∑ i, (-2*|p-m i|-|z i-q|) ≤ ∑ i, ((p^2-(m i)^2)+(z i-q)) :=
    sum_le_sum fun i _ => variance_loss (hm i) hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h ⊢
  linarith only [h,h1,h2,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

theorem rayleigh [Nonempty ι] {V Q : ι → ℝ} {gap r C : ℝ}
    (hr : 0 < r) (hg : 0 ≤ gap)
    (test : ∀ i, gap*V i ≤ Q i)
    (var : Fintype.card ι/50 ≤ ∑ i, V i)
    (energy : ∑ i, Q i ≤ Fintype.card ι*C/r) :
    gap ≤ 50*C/r := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ht := sum_le_sum (s:=univ) (fun i _ => test i)
  rw [← mul_sum] at ht
  have he := ((mul_le_mul_of_nonneg_left var hg).trans ht).trans energy
  rw [le_div_iff₀ hr] at he ⊢
  apply le_of_mul_le_mul_left _ hn
  linarith only [he]

end YM.Packet

#print axioms YM.Packet.translated
#print axioms YM.Packet.per_site
#print axioms YM.Packet.smear
#print axioms YM.Packet.gaussian
#print axioms YM.Packet.variance_loss
#print axioms YM.Packet.variance
#print axioms YM.Packet.rayleigh
