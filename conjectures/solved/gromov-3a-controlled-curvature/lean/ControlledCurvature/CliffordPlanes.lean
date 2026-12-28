module

public import ControlledCurvature.PeriodBasis
public import ControlledCurvature.FourthMoments
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Finset

variable {q : ℕ} {C : ℝ}

private lemma normalized_sq {u : Fin q → ℤ} {A : ℤ}
    (hA : 0 < A) (he : ∑ i, u i ^ 2 = A) :
    ∑ i, ((u i:ℝ) / Real.sqrt A)^2 = 1 := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have he' : ∑ i, (u i:ℝ)^2 = (A:ℝ) := by exact_mod_cast he
  simp only [div_pow,Real.sq_sqrt ha.le,← sum_div,he',div_self ha.ne']

private lemma period_moments (hq : 0 < q) (hc : CliffordBound 2 q C) :
    3/2 ≤ C ^ 2 ∧ (C ^ 2 ≤ 3/2 → ∀ t e : ℤ, (q:ℤ)*e = 4*t → Odd t → Squarefree (3*t) → False) := by
  obtain ⟨_,M,hi,hM⟩ := hc
  obtain ⟨u,v,l,hup,hvp,hu,hv,hl,hor⟩ := period_basis hi
  obtain ⟨x,hx⟩ := hup
  obtain ⟨y,hy⟩ := hvp
  let A := ∑ i, u i ^ 2
  let B := ∑ i, v i ^ 2
  have ha : 0 < A := squares_pos hu
  have hb : 0 < B := squares_pos hv
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  let p : R q := fun i => u i / Real.sqrt A
  let r : R q := fun i => v i / Real.sqrt B
  have hp : ∑ i, p i ^ 2 = 1 := normalized_sq ha rfl
  have hr : ∑ i, r i ^ 2 = 1 := normalized_sq hb rfl
  have ho : ∑ i, p i*r i = 0 := by
    have hh : ∑ i, (u i:ℝ)*v i = 0 := by exact_mod_cast hor
    simp only [p,r,div_mul_div_comm,← sum_div,hh,zero_div]
  have h (s t : ℝ) : (q:ℝ) * (∑ i, (s*p i+t*r i)^4) ≤
      C ^ 2 * (∑ i, (s*p i+t*r i)^2)^2 := by
    have hh := hM ((s / Real.sqrt A) • x + (t / Real.sqrt B) • y)
    simp only [frequency_linear,hx,hy,div_mul_eq_mul_div] at hh
    simpa only [p,r,mul_div_assoc] using hh
  obtain ⟨hlow,he⟩ := fourth_moments (by exact_mod_cast hq) hp hr ho h
  refine ⟨hlow,fun hle t e heq' hodd hs => ?_⟩
  obtain ⟨heq,h4⟩ := he hle
  simp only [p,r,div_pow,Real.sq_sqrt ha'.le,Real.sq_sqrt hb'.le] at heq
  have hl' : (q:ℝ)*(u l:ℝ)^2 = 2*A := by
    have ht := heq l
    rw [hl,Int.cast_zero,zero_pow (by decide),zero_div,add_zero] at ht
    field_simp at ht
    linarith
  refine integer_obstruction (l := l) hu hv ha hb heq' hodd hs ?_ ?_ ?_
  · exact_mod_cast hl'.symm
  · intro i
    have hi' := heq i
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    field_simp at hi'
    have hh : (B:ℝ)*(u i:ℝ)^2 + A*(v i:ℝ)^2 = B*(u l:ℝ)^2 := by
      apply mul_left_cancel₀ hq'.ne'
      linarith only [hi',congrArg (fun z : ℝ => z*B) hl']
    exact_mod_cast hh
  · have hs4 : (Real.sqrt B)^4 = (B:ℝ)^2 := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul,Real.sq_sqrt hb'.le]
    simp only [r,div_pow,hs4,← sum_div] at h4
    field_simp at h4
    rw [mul_comm _ (3:ℝ)] at h4
    exact_mod_cast h4

theorem clifford_lower (hq : 0 < q) (hc : CliffordBound 2 q C) :
    baseline 2 ≤ C := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hc.1,by convert (period_moments hq hc).1 using 1; norm_num⟩

theorem no_periods (hq : 0 < q) {t e : ℤ} (heq : (q:ℤ)*e = 4*t)
    (ho : Odd t) (hs : Squarefree (3*t)) :
    ¬ CliffordBound 2 q (baseline 2) := by
  intro hc
  have hbase : baseline 2 ^ 2 = 3/2 := by
    rw [baseline,Real.sq_sqrt (by positivity)]
    norm_num
  exact (period_moments hq hc).2 hbase.le t e heq ho hs

theorem no_exact_torus (hq : 0 < q) (ho : Odd (q:ℤ)) (hs : Squarefree (3*(q:ℤ))) :
    ¬ CliffordBound 2 q (baseline 2) :=
  no_periods hq (mul_comm (q:ℤ) 4) ho hs

theorem four_unattained : ¬ CliffordBound 2 4 (baseline 2) :=
  no_periods (t := 1) (e := 1) (by decide) (by norm_num) (by decide) (by
    rw [mul_one]
    exact Int.prime_three.squarefree)

theorem prime_obstruction (hp : q.Prime) (hq : 3 < q) :
    ¬ CliffordBound 2 q (baseline 2) := by
  apply no_exact_torus hp.pos
  · exact_mod_cast hp.odd_of_ne_two (by omega)
  · rw [show (3:ℤ)*q = ↑(3*q) by push_cast; rfl, Int.squarefree_natCast]
    exact (Nat.squarefree_mul (Nat.coprime_of_lt_prime (by decide) hq hp).symm).mpr
      ⟨Nat.prime_three.squarefree,hp.squarefree⟩

theorem no_section_two_a (Δ : ℕ → ℕ → ℝ) : ¬ SectionTwoA Δ := by
  intro h
  have he := h.2 2 53 (by decide) (by decide)
  rw [h.1.2 2 53 (by decide),add_zero] at he
  exact prime_obstruction (q := 53) (by norm_num) (by decide) he

end Gromov.Controlled
end
